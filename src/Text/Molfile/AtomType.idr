module Text.Molfile.AtomType

import Chem
import Text.Molfile.Types

%default total

||| Compute the atom type and implicit hydrogen count
||| of an atom with charge and information about
||| racicals set, that is bound to its neighbours by `MolBond`s.
export
calcMolAtomType :
     {auto fld : Foldable f}
  -> f MolBond
  -> Atom Isotope Charge p Radical h t c l
  -> Atom Isotope Charge p Radical HCount AtomType c l
calcMolAtomType ns a =
  let bs      := foldMap (toBonds . type) ns
      (hy,at) := atomTypeAndHydrogens (cast a.elem) a.radical a.charge bs
   in {type := at, hydrogen := hy} a

||| Like `calcMolAtomType` but assigns the `query` atom type to query atoms.
export
calcQMolAtomType :
     {auto fld : Foldable f}
  -> f MolBond
  -> Atom SciFiSym Charge p Radical h t c l
  -> Atom SciFiSym Charge p Radical HCount AtomType c l
calcQMolAtomType ns a =
  case a.elem of
    El i => {elem := El i} (calcMolAtomType {f,p,h,t,c,l} ns $ {elem := i} a)
    _    => {type := qtype, hydrogen := 0} a

  where
    qtype : AtomType
    qtype =
      case a.elem of
        Ak => query
        Cy => query
        Cb => query
        Hy => query
        X  => querySP3
        _  => case foldMap (toBonds . type) ns of
          BS _ _     (S _) => querySP
          BS 0 2     _     => querySP
          BS _ (S _) _     => querySP2
          _                => querySP3

||| Perceive atom types and implicit hydrogens for a .mol-file graph
export %inline
perceiveMolAtomTypes : MolGraph -> MolGraphAT
perceiveMolAtomTypes (G o g) =
  G o $ mapWithCtxt (\_,(A a ns) => calcMolAtomType ns a) g

||| Perceive atom types and implicit hydrogens for a .mol-file graph
export %inline
perceiveQMolAtomTypes : QMolGraph -> QMolGraphAT
perceiveQMolAtomTypes (G o g) =
  G o $ mapWithCtxt (\_,(A a ns) => calcQMolAtomType ns a) g
