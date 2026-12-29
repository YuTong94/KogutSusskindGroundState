import KSVacuum.CoverKernelReflectThin
import KSVacuum.CoverKernelReflectCovariance

/-!
# The sampled pushforward at every finite dyadic refinement
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {N M R T : ℕ} [NeZero N] [NeZero M] [NeZero R] [NeZero T]
  {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (h : a*s ≤ 1)

include ha hs h in
theorem dyadic_law (n : ℕ) (e : R = T*2^n) :
    MeasurePreserving (@thin N M R T (2^n))
      (boxMeasure R (magneticStep a (s/2^n) spatialPotential))
      (boxMeasure T (dyadicKernel a spatialPotential n s)) := by
  induction n generalizing T s with
  | zero =>
    rw [pow_zero,mul_one] at e
    subst R
    rw [pow_zero,pow_zero,div_one,thin_one,dyadic_zero]
    exact MeasurePreserving.id _
  | succ n ih =>
    have b : a*(s/2) ≤ 1 := by linarith only [h]
    have u := ih (T := T*2) (half_pos hs) b (by rw [e,pow_succ',mul_assoc])
    have v := merge_law (T := T) (dyadic_continuous ha (half_pos hs)
      spatialPotential_continuous n)
      (fun A B : Layer N M => (dyadic_range ha (half_pos hs) spatialPotential_continuous
        (fun Z => (spatialPotential_range Z).1) b n A B).1) (dyadic_twist ha (half_pos hs) b n)
    rw [div_div] at u
    have d : (@thin N M R T (2*2^n)) = merge ∘ thin (T*2) (2^n) :=
      funext fun U => thin_double (T := T) (2^n) U
    rw [pow_succ',pow_succ',d,dyadic_succ]
    exact v.comp u

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
