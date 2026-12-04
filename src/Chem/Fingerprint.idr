||| Representation of molecular fingerprints produced by fingerprinting
||| algorithms, needed for later score evaluations. Includes Bits and
||| FiniteBits implementations.
|||
||| Authors: buetzjul, stefan-hoeck

module Chem.Fingerprint

import Data.Bits
import Derive.Prelude

%default total
%language ElabReflection

--- Types
||| Index depending on the fingerprinting algorithm
public export
data FingerprintType = ECFP | MACCS | Topo | Elements

%runElab derive "FingerprintType" [Show, Eq]

||| Assigns the according length to the provided FingerprintType
public export
FPLength : FingerprintType -> Nat
FPLength ECFP      = 2048
FPLength MACCS     = 166
FPLength Topo      = 2048
FPLength Elements  = 118

||| An indexed type for molecular fingerprints
export
data Fingerprint : FingerprintType -> Type where
  FP : Integer -> Fingerprint t

%runElab deriveIndexed "Fingerprint" [Show, Eq, Ord]

export
Cast (Fingerprint t) Integer where
  cast (FP value) = value

||| Bit implementations for Fingerprint type.
export
{t : _} -> Bits (Fingerprint t) where
  Index              = Fin (FPLength t)
  testBit (FP val) x = testBit val $ finToNat x
  zeroBits           = FP zeroBits
  bit x              = FP (bit $ finToNat x)
  shiftR (FP val) x  = FP (shiftR val $ finToNat x)
  shiftL (FP val) x  = FP (shiftL val $ finToNat x)
  xor (FP x) (FP y)  = FP (xor x y)
  FP x .|. FP y      = FP (x .|. y)
  FP x .&. FP y      = FP (x .&. y)
  oneBits            = FP (shiftL 1 (FPLength t) - 1)

||| Popcount implenetation for arbitrary integers, since they are used for
||| Fingerprint.
pcount : Integer -> Nat
pcount x =
  assert_total $ case x <= 0 of
    True  => 0
    False => popCount (cast {to = Bits32} x) + pcount (shiftR x 32)

||| FiniteBits implementations for Fingerprint type
export
{t : _} -> FiniteBits (Fingerprint t) where
  popCount (FP val) = pcount val
  bitSize           = FPLength t
  bitsToIndex x     = x

-- Usefull functions:
||| Sets a bit if a condition is met
export
setBitsIf : (b : Bits a) => Index @{b} -> Bool -> a -> a
setBitsIf ix True v  = setBit v ix
setBitsIf ix False v = v

||| Wrapper for Integer into a Fin
modToFin : {n : Nat} -> (0 p : IsSucc n) => Integer -> Fin n
modToFin {n = S k} x = restrict k x

||| Sets a bit for a provided hash, adjusted to the length of the Fingerprint.
export
setHashBit :
     {t : _}
  -> (0 p : IsSucc (FPLength t))
  => Fingerprint t
  -> Integer
  -> Fingerprint t
setHashBit fp hash = setBit fp $ modToFin hash

||| Returns a list of indices for every set bit
export
setBitIndices : {t : _} -> Fingerprint t -> List Nat
setBitIndices fp = map finToNat $ filter (testBit fp) (allFins (FPLength t))

||| Pretty print for the Fingerprint value, version and bitlength
export
showFP :
      {t : _}
      -> Fingerprint t
      -> String
showFP (FP val) =
  "Value: " ++ show val ++ ", Version: " ++ show t ++
    ", Bitlength: " ++ show (FPLength t)

