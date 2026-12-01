||| Some of the refined types in here should probably
||| go to their own dedicated module
module Text.Molfile.Types

import Data.ByteString
import Data.SortedMap
import Derive.Finite
import Derive.Prelude
import Derive.Refined
import Text.ILex
import public Text.Molfile.SData
import public Chem
import public Data.Vect

%default total
%language ElabReflection
%hide Language.Reflection.TT.Count

--------------------------------------------------------------------------------
--          V2000 Mol Lines
--------------------------------------------------------------------------------

||| An uninterpreted line in a v2000 mol file
public export
record MolLine where
  constructor MkMolLine
  value : String

export %inline
Interpolation MolLine where
  interpolate = value

export %inline
Cast ByteString MolLine where
  cast = MkMolLine . toString . dropWhileEnd isNL

%runElab derive "MolLine" [Show,Eq,Ord,FromString]

--------------------------------------------------------------------------------
--          Counts Line
--------------------------------------------------------------------------------

------------------------------
-- MolVersion

public export
data MolVersion = V2000 | V3000

%runElab derive "MolVersion" [Eq,Ord,Show,Finite]

export %inline
Interpolation MolVersion where interpolate = show

------------------------------
-- ChiralFlag

public export
data ChiralFlag = NonChiral | Chiral

%runElab derive "ChiralFlag" [Eq,Ord,Show,Finite]

export %inline
Interpolation ChiralFlag where
  interpolate NonChiral = "0"
  interpolate Chiral    = "1"

--------------------------------------------------------------------------------
--          Atoms
--------------------------------------------------------------------------------

------------------------------
-- SciFiSym

||| Query atom symbols as used in SciFinder
public export
data SciFiSym : Type where
  ||| Regular isotope
  El : Isotope -> SciFiSym

  ||| Any halogen
  X  : SciFiSym

  ||| Any metal
  M  : SciFiSym

  ||| Any atom except H
  A  : SciFiSym

  ||| Any atom except C or H
  Q  : SciFiSym

  ||| Any carbon chain
  Ak : SciFiSym

  ||| Any cycle
  Cy : SciFiSym

  ||| Any carbocycle
  Cb : SciFiSym

  ||| Any heterocycle
  Hy : SciFiSym

%runElab derive "SciFiSym" [Show,Eq]

export
Interpolation SciFiSym where
  interpolate (El x) =
    case x of
      MkI H (Just 2) => "D"
      MkI H (Just 3) => "T"
      MkI e _        => symbol e
  interpolate x      = show x

public export %inline
Cast Elem SciFiSym where cast = El . cast

public export %inline
Cast Isotope SciFiSym where cast = El

public export %inline
Cast AromElem SciFiSym where cast = cast . elem

public export %inline
Cast AromIsotope SciFiSym where cast = cast . cast {to = Isotope}

export
massAS : SciFiSym -> Maybe MassNr
massAS (El i) = i.mass
massAS _      = Nothing

------------------------------
-- StereoParity

||| Atom Stereo parity encoded in V2000 CTAB
public export
data StereoParity =
    NoStereo
  | OddStereo
  | EvenStereo
  | AnyStereo

%runElab derive "StereoParity" [Eq,Ord,Show,Finite]

export %inline
Interpolation StereoParity where
  interpolate NoStereo   = "0"
  interpolate OddStereo  = "1"
  interpolate EvenStereo = "2"
  interpolate AnyStereo  = "3"

------------------------------
-- StereoCareBox

||| Stereo care box encoded in V2000
public export
data  StereoCareBox = IgnoreStereo | MatchStereo

export %inline
Interpolation StereoCareBox where
  interpolate IgnoreStereo = "0"
  interpolate MatchStereo  = "1"

%runElab derive "StereoCareBox" [Eq,Ord,Show,Finite]

------------------------------
-- Valence

||| Valence of atoms
|||
||| NOTE: In a V2000 molfile 15 is zero valence,
||| while 0 means no marking
public export
record Valence where
  constructor MkValence
  value : Bits8
  {auto 0 prf : value <= 15}

export %inline
Interpolation Valence where
  interpolate = show . value

namespace Valence
  %runElab derive "Valence" [Show,Eq,Ord,RefinedInteger]

export
Finite Valence where
  values = mapMaybe refineValence [0..15]

------------------------------
-- H0Designator

||| Reduntant hydrogen count flag
public export
data H0Designator = H0NotSpecified | NoHAllowed

export %inline
Interpolation H0Designator where
  interpolate H0NotSpecified = "0"
  interpolate NoHAllowed     = "1"

%runElab derive "H0Designator" [Eq,Ord,Show,Finite]

------------------------------
-- Hydrogen Count

||| HCount plus 1: 0 means "not explicitly given"
||| 1 means "explicitly 0" and so on.
public export
record HydrogenCount where
  constructor MkHC
  value : Bits8
  {auto 0 prf : value <= 5}

export %inline
Interpolation HydrogenCount where
  interpolate = show . value

namespace HydrogenCount
  %runElab derive "HydrogenCount" [Show,Eq,Ord,RefinedInteger]

export
Finite HydrogenCount where
  values = mapMaybe refineHydrogenCount [0..5]

||| We encode coordinates as a sufficiently precise integer
||| to prevent loss of precision during parsing.
public export
record Coordinate where
  constructor MkCoordinate
  value : Integer
  {auto 0 prf : FromTo (-9999_9999) 99999_9999 value}

public export
Precision : Integer
Precision = 10000

export %inline
Cast Coordinate Double where
  cast x = cast x.value / cast Precision

dec : Integer -> String
dec i = padLeft 4 '0' (show (abs i `mod` Precision))

disp : Integer -> String
disp i = show (i `div` Precision) ++ "." ++ dec i

dispShort : Integer -> String
dispShort v =
  case v `mod` Precision of
    0 => show (v `div` Precision)
    n => "\{show (v `div` Precision)}.\{dot $ [<] <>< unpack (dec n)}"

  where
    dot : SnocList Char -> String
    dot (t:<'0') = dot t
    dot sc       = pack (sc <>> [])

export
Interpolation Coordinate where
  interpolate s = padLeft 10 ' ' $
    if s.value < 0 then "-" ++ disp (abs s.value) else disp s.value

||| Space-efficient version of `interpolate` to be used in V3000
||| mol files.
export
dispCoordShort : Coordinate -> String
dispCoordShort (MkCoordinate v) =
  if v < 0 then "-" ++ dispShort (abs v) else dispShort v

namespace Coordinate
  %runElab derive "Coordinate" [Show,Eq,Ord,RefinedInteger]

||| Convenience alias for `Vect 3 Coordinates`
public export
0 Coordinates : Type
Coordinates = Vect 3 Coordinate

public export
record AtomGroup where
  constructor G
  nr    : Nat
  lbl   : String

%runElab derive "AtomGroup" [Show,Eq]

||| Regular atom loaded from a .mol file.
|||
||| Note: .mol files support additional atom symbols
||| (for instance, for queries), but for real-world molecules,
||| this is the type to use.
|||
||| The type parameters are used for implicit hydrogens and atom types,
||| which are `()` for freshly loaded `MolAtom`s but more specific after
||| atom type perception.
public export
0 MolAtom' : (a,h,t,c : Type) -> Type
MolAtom' a h t c = Atom a Charge Coordinates Radical h t c (Maybe AtomGroup)

||| Regular atom loaded from a .mol file.
|||
||| See also `QAtom`
public export
0 MolAtom : Type
MolAtom = MolAtom' Isotope () () ()

||| .mol-file atom with perceived atom type and computed
||| implicit hydrogen count
public export
0 MolAtomAT : Type
MolAtomAT = MolAtom' Isotope HCount AtomType ()

||| Query atom loaded from a .mol file.
public export
0 QAtom : Type
QAtom = MolAtom' SciFiSym () () ()

||| Query atom loaded from a .mol file with perceived atom type and
||| computed implicit hydrogen count
public export
0 QAtomAT : Type
QAtomAT = MolAtom' SciFiSym HCount AtomType ()

public export
Cast Elem a => Cast Elem (MolAtom' a () () ()) where
  cast el = MkAtom (cast el) 0 [0,0,0] NoRadical () () () Nothing

--------------------------------------------------------------------------------
--          Bonds
--------------------------------------------------------------------------------

------------------------------
-- BondType

public export
data QueryBondType : Type where
  BT            : BondOrder -> QueryBondType
  Arom          : QueryBondType
  SngOrDbl      : QueryBondType
  SngOrAromatic : QueryBondType
  DblOrAromatic : QueryBondType
  AnyBond       : QueryBondType

export %inline
Interpolation QueryBondType where
  interpolate (BT b)        = interpolate b
  interpolate Arom          = "4"
  interpolate SngOrDbl      = "5"
  interpolate SngOrAromatic = "6"
  interpolate DblOrAromatic = "7"
  interpolate AnyBond       = "8"

%runElab derive "QueryBondType" [Eq,Show,Ord]

------------------------------
-- BondStereo

||| Stereoinformation represented in molfiles
public export
data BondStereo = NoBondStereo | Up | Either | Down

export %inline
Interpolation BondStereo where
  interpolate NoBondStereo = "0"
  interpolate Up           = "1"
  interpolate Either       = "4"
  interpolate Down         = "6"

%runElab derive "BondStereo" [Ord,Eq,Show,Finite]

------------------------------
-- BondTopo

||| Bond topology encoded in CTAB V2000
public export
data BondTopo = AnyTopology | Ring | Chain

export %inline
Interpolation BondTopo where
  interpolate AnyTopology = "0"
  interpolate Ring        = "1"
  interpolate Chain       = "2"

%runElab derive "BondTopo" [Eq,Show,Ord,Finite]

public export
record MolBond where
  constructor MkBond
  ||| Flag indicating whether the bond goes from the
  ||| atom with the smaller index to the one with the larger index
  ||| or vice versa.
  |||
  ||| We need this to figure out in which direction wedged bonds should
  ||| point.
  firstSmaller : Bool
  type         : BondOrder
  stereo       : BondStereo

%runElab derive "MolBond" [Eq,Show]

export %inline
Cast MolBond BondOrder where cast = type

export %inline
Cast BondOrder MolBond where cast t = MkBond False t NoBondStereo

export %inline
Cast MolBond BondStereo where cast = stereo

export %inline
Cast BondStereo MolBond where cast = MkBond False Single

--------------------------------------------------------------------------------
--          MolFile
--------------------------------------------------------------------------------

public export
data SGroupType = SUP | Other

%runElab derive "SGroupType" [Show,Eq,Finite]

public export
0 MolGraph' : (a,h,t,c : Type) -> Type
MolGraph' a h t c = Graph MolBond (MolAtom' a h t c)

public export
0 MolGraph : Type
MolGraph = MolGraph' Isotope () () ()

||| .mol-file graph with perceived atom types and computed
||| implicit hydrogen counts
public export
0 MolGraphAT : Type
MolGraphAT = MolGraph' Isotope HCount AtomType ()

public export
0 QMolGraph : Type
QMolGraph = MolGraph' SciFiSym () () ()

public export
0 QMolGraphAT : Type
QMolGraphAT = MolGraph' SciFiSym HCount AtomType ()

export %inline
toQMolgraph : MolGraph' Isotope h t c -> MolGraph' SciFiSym h t c
toQMolgraph = map {elem $= El}

public export
record Molfile' (a,h,t,c : Type) where
  constructor MkMolfile
  name    : MolLine
  info    : MolLine
  comment : MolLine
  graph   : MolGraph' a h t c
  dat     : List StructureData

%runElab derive "Molfile'" [Show,Eq]

export %inline
emptyMolFile : Molfile' a h t c
emptyMolFile = MkMolfile "" "" "" (G 0 empty) []

public export
0 Molfile : Type
Molfile = Molfile' Isotope () () ()

public export
0 MolfileAT : Type
MolfileAT = Molfile' Isotope HCount AtomType ()

public export
0 QMolfile : Type
QMolfile = Molfile' SciFiSym () () ()

public export
0 QMolfileAT : Type
QMolfileAT = Molfile' SciFiSym HCount AtomType ()

export
Cast (Molfile' Isotope h t c) (Molfile' SciFiSym h t c) where
  cast = {graph $= toQMolgraph}

--------------------------------------------------------------------------------
--          Error
--------------------------------------------------------------------------------

public export
data MolErr : Type where
  MCharge     : Integer -> MolErr
  MMass       : Integer -> MolErr
  MRadical    : Integer -> MolErr
  MBondOrder  : Integer -> MolErr
  MBondStereo : Integer -> MolErr
  MEntries    : MolErr
  MAbbr       : MolErr
  MNode       : Nat -> MolErr
  MSym        : SciFiSym -> MolErr

%runElab derive "MolErr" [Show,Eq]

export
Interpolation MolErr where
  interpolate v = "Invalid " ++ case v of
    MCharge     x => "charge: \{show x}"
    MMass       x => "mass number: \{show x}"
    MRadical    x => "radical: \{show x}"
    MBondOrder  x => "bond order: \{show x}"
    MBondStereo x => "bond stereo: \{show x}"
    MNode       x => "node: \{show x}"
    MEntries      => ".mol file: More than one entry"
    MAbbr         => "abbreviation"
    MSym x        => "atom symbol: \{x}"

export
toMolAtom : MolAtom' SciFiSym h t c -> Either MolErr (MolAtom' Isotope h t c)
toMolAtom x =
  case x.elem of
    El i => Right $ {elem := i} x
    as   => Left (MSym as)

export
toMolfile : Molfile' SciFiSym h t c -> Either MolErr (Molfile' Isotope h t c)
toMolfile m = (\g2 => {graph := g2} m) <$> traverseEither toMolAtom m.graph
