import KSVacuum.MicroHeatSemigroup
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Dyadic magnetic convolution on a finite product of spatial links
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

abbrev LinkField (I : Type) := I → GroupQ

abbrev FieldKernel (I : Type) := LinkField I → LinkField I → ℝ

abbrev lawField (I : Type) [Fintype I] := Measure.pi (fun _ : I => probability)

variable {I : Type} [Fintype I]

def fieldChain (F G : FieldKernel I) (P Q : LinkField I) :=
  ∫ Z, F P Z * G Z Q ∂lawField I

def freeDensity (t : ℝ) (P Q : LinkField I) := ∏ i, oneLink t (P i) (Q i)

def magneticStep (a s : ℝ) (V : LinkField I → ℝ) (P Q : LinkField I) :=
  exp (-(s/(2*a)) * V P) * freeDensity (a*s) P Q * exp (-(s/(2*a)) * V Q)

def dyadicKernel (a : ℝ) (V : LinkField I → ℝ) : ℕ → ℝ → FieldKernel I
  | 0,s => magneticStep a s V
  | n+1,s => fieldChain (dyadicKernel a V n (s/2)) (dyadicKernel a V n (s/2))

def kernelLimit (a s : ℝ) (V : LinkField I → ℝ) (P Q : LinkField I) :=
  limUnder atTop (fun n => dyadicKernel a V n s P Q)

theorem dyadic_zero (a : ℝ) (V : LinkField I → ℝ) (s : ℝ) :
    dyadicKernel a V 0 s = magneticStep a s V := rfl

theorem dyadic_succ (a : ℝ) (V : LinkField I → ℝ) (n : ℕ) (s : ℝ) :
    dyadicKernel a V (n+1) s =
      fieldChain (dyadicKernel a V n (s/2)) (dyadicKernel a V n (s/2)) := rfl

theorem freeChain {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    fieldChain (freeDensity (I := I) s) (freeDensity t) = freeDensity (s+t) := by
  funext P Q
  unfold fieldChain freeDensity
  simp_rw [← prod_mul_distrib]
  let f := fun i z => oneLink s (P i) z * oneLink t z (Q i)
  rw [integral_fintype_prod_eq_prod (E := fun _ : I => GroupQ) f]
  exact prod_congr rfl fun i _ => oneLink_add hs ht (P i) (Q i)

theorem free_mass {s : ℝ} (hs : 0 < s) (P : LinkField I) :
    (∫ Z, freeDensity s P Z ∂lawField I) = 1 := by
  unfold freeDensity
  rw [integral_fintype_prod_eq_prod (E := fun _ : I => GroupQ) (fun i z => oneLink s (P i) z)]
  exact prod_eq_one fun i _ => oneLink_mass hs (P i)

end KSVacuum.Physical.PW.Micro
