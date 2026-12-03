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

testStereo : String -> (n : Nat) -> Fin n -> List (BStereo n) -> PropertyT ()
testStereo s n x exp =
  case sizedGraph n (readSG s) of
    Left f  => failWith Nothing (graphErr s n f)
    Right g => stereoBonds g x === exp

||| Tests the openbabel specification for the pov atom.
||| We look from the first in the list to the chiral centre.
prop_stereo_pov : Property
prop_stereo_pov =
  property1 $ Prelude.do
  -- X[..].. -> w/wo H; w/wo Ringe; 4 tests
  -- wo H, wo R
  testStereo "N[C@@](Br)(C)O" 5 1 [Bnd 0, Bnd 2, Bnd 3, Bnd 4]
  -- w H, wo R
  testStereo "N[C@H](O)C" 4 1 [Bnd 0, ImpH, Bnd 2, Bnd 3]
  -- wo H, w R
  testStereo "O1N[C@]1(C)Br" 5 2 [Bnd 1, Bnd 0, Bnd 3, Bnd 4]
  -- w H, w R
  testStereo "O1N[C@H]1Br" 4 2 [Bnd 1, ImpH, Bnd 0, Bnd 3]

  --  [..H].. -> w/wo Rings; 2 tests
  --  wo R
  testStereo "[C@H](N)(O)C" 4 0 [ImpH, Bnd 1, Bnd 2, Bnd 3]
  --  w R
  testStereo "[C@H](N)(O1)C1" 4 0 [ImpH, Bnd 1, Bnd 2, Bnd 3]

  --  [..]X.. -> 1 test
  testStereo "[C@](C)(Br)(N)O" 5 0 [Bnd 1, Bnd 2, Bnd 3, Bnd 4]

  --  [..]1 -> w/wo Zusatzringe; 2 tests
  -- only openings
  testStereo "[C@@]12(NC1)OCC2" 6 0 [Bnd 2, Bnd 5, Bnd 1, Bnd 3]
  -- closing and opening
  testStereo "C1N[C@@]12CCO2" 6 2 [Bnd 1, Bnd 0, Bnd 5, Bnd 3]

export
props : Group
props =
  MkGroup "Text.Smiles.Stereo"
    [ ("prop_stereo_pov", prop_stereo_pov)
    ]
