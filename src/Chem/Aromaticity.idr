module Chem.Aromaticity

import Chem.Atom
import Chem.AtomType
import Chem.Elem
import Chem.Isotope
import Chem.Types
import Data.Graph.Indexed
import Data.Graph.Indexed.Ring.Relevant
import Data.Graph.Indexed.Util.Bipartite
import Data.SortedMap
import Data.SortedSet
import Derive.Prelude
import Text.Molfile.Types

%default total
%language ElabReflection

--------------------------------------------------------------------------------
-- Types
--------------------------------------------------------------------------------

public export
data QArom = QAFalse | QATrue | QAEither

%runElab derive "QArom" [Show,Eq]

export %inline
Cast Bool QArom where
  cast False = QAFalse
  cast True  = QATrue

export %inline
Cast QArom Bool where
  cast QAFalse = False
  cast _       = True

public export
record AromBond' (b,a : Type) where
  constructor AB
  type : a
  arom : b

%runElab derive "AromBond'" [Show,Eq,Ord]

public export
0 AromBond : Type -> Type
AromBond = AromBond' Bool

public export
0 AromQBond : Type -> Type
AromQBond = AromBond' QArom

export
Cast b1 b2 => Cast a1 a2 => Cast (AromBond' a1 b1) (AromBond' a2 b2) where
  cast (AB t a) = AB (cast t) (cast a)

||| True, if the given node is connected to at least one aromatic edge.
export %inline
isAromatic : IGraph k (AromBond e) n -> Fin k -> Bool
isAromatic g = any arom . neighboursAsAL g

export %inline
Cast a BondOrder => Cast (AromBond a) BondOrder where
  cast = cast . type

--------------------------------------------------------------------------------
-- AromBonds
--------------------------------------------------------------------------------

||| Bonds count similar to `AtomType.Bonds` but including a counter for
||| aromatic bonds.
public export
record AromBonds where
  constructor ABS
  single : Nat
  arom   : Nat
  double : Nat
  triple : Nat

||| Total number of bonds
export
numBonds : AromBonds -> Nat
numBonds (ABS s a d t) = s + a + d + t

||| Total bond order
|||
||| Note: This assumes that there is a reasonable configuration of aromatic
|||       bonds (2 or 3). Otherwise, aromatic bonds are just ignored.
export
totalBondOrder : AromBonds -> Nat
totalBondOrder (ABS s a d t) =
  let rem = s + 2 * d + 3 * t
   in case a of
        2 => rem + 3
        3 => rem + 4
        _ => rem

--------------------------------------------------------------------------------
-- Utilities
--------------------------------------------------------------------------------

public export
data AromContrib : Type where
  None : AromContrib
  Val  : Nat -> AromContrib
  Any  : AromContrib

%runElab derive "AromContrib" [Show,Eq]

export
Semigroup AromContrib where
  None  <+> _     = None
  _     <+> None  = None
  Any   <+> _     = Any
  _     <+> Any   = Any
  Val x <+> Val y = Val (x+y)

export
Monoid AromContrib where
  neutral = Val 0

0 Edges : Nat -> Type
Edges k = SortedMap (Fin k, Fin k) QArom

toPair : Fin k -> Fin k -> (Fin k, Fin k)
toPair x y = if x > y then (y,x) else (x,y)

%inline edgeQArom : Fin k -> Fin k -> Edges k -> QArom
edgeQArom x y = fromMaybe QAFalse . lookup (toPair x y)

-- we use `n & 7 == 4` here, because the contribution of
-- every node is counted twice
qhueckel : AromContrib -> QArom
qhueckel Any     = QAEither
qhueckel None    = QAFalse
qhueckel (Val n) = cast $ prim__and_Integer (cast n) 7 == 4

--------------------------------------------------------------------------------
-- Aromaticity Perception
--------------------------------------------------------------------------------

parameters {0 e,n   : Type}
           (contrib : n -> AromContrib)

  ||| Perceives aromaticity for a query graph using the given contribution
  ||| function.
  export
  qaromatizeI : {k : _} -> IGraph k e n -> IGraph k (AromQBond e) n
  qaromatizeI {k} g =
    let bs := foldl (pairs [] neutral) empty (map ecycle . cr $ computeCrAndMCB g)
     in IG $ mapWithIndex (toArom bs) g.graph

    where
      toArom : Edges k -> Fin k -> Adj k e n -> Adj k (AromQBond e) n
      toArom ps m = {neighbours $= mapKV (\n,v => AB v $ edgeQArom m n ps)}

      pairs : List (Fin k, Fin k) -> AromContrib -> Edges k -> ECycle k -> Edges k
      pairs xs k es all@(E x y _ :: ys) =
        case contrib (lab g x) <+> contrib (lab g y) of
          None => es
          v    => pairs (toPair x y :: xs) (k<+>v) es ys
      pairs xs k es [] =
        case qhueckel k of
          QAFalse => es
          qa      => foldl (\m,p => insert p qa m) es xs

  ||| Perceives aromaticity for a mol graph using the given contribution
  ||| function.
  export %inline
  aromatizeI : {k : _} -> IGraph k e n -> IGraph k (AromBond e) n
  aromatizeI = mapFst cast . qaromatizeI

  ||| Perceives aromaticity for a query graph using the given contribution
  ||| function.
  export %inline
  qaromatize : Graph e n -> Graph (AromQBond e) n
  qaromatize (G o g) = G o $ qaromatizeI g

  ||| Perceives aromaticity for a mol graph using the given contribution
  ||| function.
  export %inline
  aromatize : Graph e n -> Graph (AromBond e) n
  aromatize (G o g) = G o $ aromatizeI g

--------------------------------------------------------------------------------
-- Models
--------------------------------------------------------------------------------

atMap : SortedMap (Elem,Charge,Hybridization) Nat
atMap =
  SortedMap.fromList
    [ ((C,0,SP2), 1)
    , ((C,0,SP), 1)
    , ((C,1,Planar), 0)
    , ((C,(-1),SP), 1)
    , ((C,(-1),SP2), 1)
    , ((C,(-1),SP3), 2)
    , ((B,0,SP2), 0)
    , ((O,0,SP3), 2)
    , ((S,0,SP3), 2)
    , ((N,0,SP3), 2)
    , ((N,0,SP2), 1)
    , ((N,(-1),SP3), 2)
    , ((N,(-1),SP2), 1)
    , ((N,1,SP2), 1)
    , ((P,0,SP3), 2)
    , ((P,0,SP2), 1)
    , ((P,(-1),SP3), 2)
    , ((P,(-1),SP2), 1)
    , ((P,1,SP2), 1)
    , ((As,0,SP3), 2)
    , ((Se,0,SP3), 2)
    ]

export
atomType : Cast e Elem => Atom e Charge p r h AtomType c l -> AromContrib
atomType a =
  maybe None Val $ lookup (cast a.elem, a.charge, a.type.hybridization) atMap

export
sciFiSym : Cast e SciFiSym => Atom e Charge p r h AtomType c l -> AromContrib
sciFiSym (MkAtom el c p r h t ch lb) =
  case cast {to = SciFiSym} el of
    El i => atomType $ MkAtom i c p r h t ch lb
    _    => case t.hybridization of
      SP3 => Any
      SP2 => Val 1
      SP  => Val 1
      _   => None

--------------------------------------------------------------------------------
-- Kekulization
--------------------------------------------------------------------------------

public export
0 KAtom : (e,c,p,r,h,ch,l : Type) -> Type
KAtom e c p r h ch l = Atom e c p r h AtomType ch l

parameters {0 b,e,c,p,r,h,ch,l : Type}
           {auto cb : Cast b BondOrder}
           (setdbl  : b -> b)

  available : IGraph k b (KAtom e c p r h ch l) -> Fin k -> Bool
  available g x =
   let A l es := adj g x
    in S (count ((Dbl ==) . cast) es) == l.type.double

  export
  kekulize : Graph b (KAtom e c p r h ch l) -> Graph b (KAtom e c p r h ch l)
  kekulize (G k g) =
   let es := map setdbl <$> matchEdgesWhere g (available g)
    in G k $ insEdges es g
