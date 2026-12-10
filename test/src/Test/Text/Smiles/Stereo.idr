module Test.Text.Smiles.Stereo

import Test.Text.Smiles.Generators

%default total

Cast SmilesAtom HCount where
  cast (SubsetAtom elem arom) = 0
  cast (Bracket x) = cast x

readSG : String -> SmilesGraph
readSG = either (const $ G _ empty) id . readSmiles'

sizedGraph : (k : Nat) -> Graph e n -> Either Nat (IGraph k e n)
sizedGraph k (G f g) =
  case hdecEq k f of
    Just0 prf => Right $ rewrite prf in g
    Nothing0  => Left f

graphErr : String -> (exp,found : Nat) -> String
graphErr s x f =
  "Invalid graph order for \{s}. Expected \{show x} but found \{show f}."

||| Args: SMILES string, graph size, chiral centre idx, expected POV
testStereo : String -> (n : Nat) -> Fin n -> List (BStereo n) -> PropertyT ()
testStereo s n x exp =
  case sizedGraph n (readSG s) of
    Left f  => failWith Nothing (graphErr s n f)
    Right g => stereoBonds g x === exp

||| Tests the OpenSMILES specification for the POV atom.
||| The POV is defined by looking from the first neighbour
||| in the list towards the chiral centre.
prop_stereo_pov : Property
prop_stereo_pov =
  property1 $ Prelude.do
  -- X[..]..
  testStereo "N[C@@](Br)(C)O" 5 1 [Bnd 0, Bnd 2, Bnd 3, Bnd 4]
  testStereo "N[C@H](O)C"     4 1 [Bnd 0, ImpH, Bnd 2, Bnd 3]
  testStereo "O1N[C@]1(C)Br"  5 2 [Bnd 1, Bnd 0, Bnd 3, Bnd 4]
  testStereo "O1N[C@H]1Br"    4 2 [Bnd 1, ImpH, Bnd 0, Bnd 3]

  --  [..H]..
  testStereo "[C@H](N)(O)C"   4 0 [ImpH, Bnd 1, Bnd 2, Bnd 3]
  testStereo "[C@H](N)(O1)C1" 4 0 [ImpH, Bnd 1, Bnd 2, Bnd 3]

  --  [..]X..
  testStereo "[C@](C)(Br)(N)O" 5 0 [Bnd 1, Bnd 2, Bnd 3, Bnd 4]

  --  [..]1
  testStereo "C1N[C@@]12CCO2"   6 2 [Bnd 1, Bnd 0, Bnd 5, Bnd 3]
  testStereo "[C@@]12(NC1)OCC2" 6 0 [Bnd 2, Bnd 5, Bnd 1, Bnd 3]
  -- Ring opening 2 precedes ring opening 1, so the corresponding
  -- ring closures (Bnd 5, Bnd 2) appear in that order.
  testStereo "[C@@]21(NC1)OCC2" 6 0 [Bnd 5, Bnd 2, Bnd 1, Bnd 3]

export
props : Group
props =
  MkGroup "Text.Smiles.Stereo"
    [ ("prop_stereo_pov", prop_stereo_pov)
    ]
