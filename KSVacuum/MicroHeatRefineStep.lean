import KSVacuum.MicroHeatRefineError

/-!
# Integrating the local defect and propagating two copies
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Function (uncurry)
variable {I : Type} [Fintype I]

theorem integrate_defect {f g h : LinkField I → ℝ} {C : ℝ}
    (hf : Integrable f (lawField I)) (hg : Integrable g (lawField I))
    (hh : Integrable h (lawField I)) (e : ∀ Z, |f Z - g Z| ≤ C * h Z) :
    |(∫ Z, f Z ∂lawField I) - ∫ Z, g Z ∂lawField I| ≤ C * ∫ Z, h Z ∂lawField I := by
  rw [← integral_sub hf hg,← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono (hf.sub hg).abs (hh.const_mul C) e)

theorem first_defect {V : LinkField I → ℝ} {a s K : ℝ}
    (ha : 0 < a) (hs : 0 < s) (hK : 0 ≤ K) (u : 36*(a*s) ≤ 1)
    (v : Continuous V) (p : ∀ Z, 0 ≤ V Z)
    (lip : ∀ P Q, |V P - V Q| ≤ K * displacement P Q)
    (P Q : LinkField I) :
    |dyadicKernel a V 1 s P Q - dyadicKernel a V 0 s P Q| ≤
      unitError I a K s * freeDensity (36*(a*s)) P Q := by
  have b := magnetic_continuous ha (half_pos hs) v
  have t := mul_pos ha (half_pos hs)
  have r : 0 < 36*(a*(s/2)) := by positivity
  have c := free_continuous (I := I) t
  have d := free_continuous (I := I) r
  have m := integrate_defect (field_integrable b b P Q)
    ((field_integrable c c P Q).const_mul (exp (stepArgument a s V P Q)))
    (field_integrable d d P Q) (C := unitError I a K s)
    (fun Z => midpoint_error ha hs hK u p lip P Z Q)
  rw [integral_const_mul] at m
  change |fieldChain _ _ P Q - exp (stepArgument a s V P Q) *
    fieldChain (freeDensity _) (freeDensity _) P Q| ≤ unitError I a K s *
    fieldChain (freeDensity _) (freeDensity _) P Q at m
  rw [freeChain t t,freeChain r r,show a*(s/2)+a*(s/2) = a*s by ring,
    show 36*(a*(s/2))+36*(a*(s/2)) = 36*(a*s) by ring,
    ← argument_form] at m
  exact m

theorem propagate_point {x y z w X Y A B c : ℝ}
    (e : |x-y| ≤ c*A) (f : |z-w| ≤ c*B)
    (p : 0 ≤ z) (u : z ≤ Y) (q : 0 ≤ y) (v : y ≤ X) :
    |x*z - y*w| ≤ c * (A*Y + X*B) := by
  rw [show x*z-y*w = (x-y)*z + y*(z-w) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg p,abs_of_nonneg q]
  have i := mul_le_mul e u p ((abs_nonneg _).trans e)
  have j := mul_le_mul v f (abs_nonneg _) (q.trans v)
  linarith only [i,j]

end KSVacuum.Physical.PW.Micro
