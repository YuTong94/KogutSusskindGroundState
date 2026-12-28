import KSVacuum.PWIntegrate
import KSVacuum.PWTrace

/-!
Small exact-arithmetic checks accompanying the universal proofs in
PWIntegrate and PWTrace. Run with lake env lean tools/LinkExamples.lean.
-/

open KSVacuum.Physical.PW KSVacuum.Physical.Tensor

namespace LinkExamples

def zeroSpin : Idx 0 := ⟨0,0,0⟩
def up : Idx 1 := ⟨1,0,0⟩
def down : Idx 1 := ⟨1,1,1⟩
def ident (_ : Unit) : Term := ⟨1,0,0,0,0,0⟩

#guard rationalMoment 0 0 0 0 == 1
#guard rationalMoment 12 3 0 0 == 0
#guard rationalMoment 2 2 0 0 == 1/24
#guard rationalMoment 2 2 2 2 == 1/1920
#guard entryDigits 0 zeroSpin zeroSpin ident == (1,0)
#guard entryDigits 0 up down ident == (0,0)

-- Both spin-1/2 normalizations contribute a factor of √2.
#guard (entryDigits 0 up up ident).1 * 2 == (factors 4 (cost 1 1 0) : ℤ)
#guard (entryDigits 0 down down ident).1 * 2 == (factors 4 (cost 1 1 0) : ℤ)

-- Before the normalization factor the real insertion has expectation 1/4.
#guard (entryDigits 1 zeroSpin up (fun _ : Unit => reTerm)).1 * 4 ==
  (factors 4 (cost 0 1 1) : ℤ)
#guard sign (0,0,0,0) == 1
#guard sign (1,1,0,0) == -1
#guard sign (1,2,0,0) == 0

end LinkExamples
