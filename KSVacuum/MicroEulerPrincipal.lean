import KSVacuum.MicroEulerFirst
import KSVacuum.MicroEulerIdentity

/-!
# Time and endpoint derivatives of the physical principal function
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset

variable {A B C : RealField N M} {p w v : RealPath N M} {z : SpeedField N M}
  {m r : ℝ}

variable {s : ℝ} (h : Near r A B (uniform N M (s^2))) (u : Short r)
  (hs : 0 < s)
include h u hs

theorem Near.time_deriv :
    HasDerivAt (fun x => principal r x A B)
      (ambientPotential B - 2 * mass (tangent r A B (uniform N M (s^2)) 1) / s^2) s := by
  have g : HasDerivAt (fun x : ℝ => x^2) (2*s) s := by
    simpa using hasDerivAt_pow 2 s
  have e : ∀ᶠ _ : ℝ in 𝓝 s, ∀ i, ‖B i‖ = 1 := Eventually.of_forall fun _ => h.last
  have c := Near.first_variation (A := A) (r := r) (U := fun _ => B)
    (b := fun x => x^2) h (hasDerivAt_const s B) g e u (sq_nonneg _)
  apply (c.div (hasDerivAt_id' s) hs.ne').congr_deriv
  rw [h.cost_identity u (sq_nonneg _)]
  simp only [momentum,Pi.zero_apply,inner_zero_right,mul_zero,sum_const_zero]
  field_simp
  ring

omit hs in
theorem Near.field_deriv {U : ℝ → RealField N M} {t : ℝ} (b : U t = B)
    (f : HasDerivAt U C t) (e : ∀ᶠ x in 𝓝 t, ∀ i, ‖U x i‖ = 1) :
    HasDerivAt (fun x => principal r s A (U x))
      (momentum (tangent r A B (uniform N M (s^2)) 1) C / s) t := by
  subst B
  have c := Near.first_variation (A := A) (r := r) (b := fun _ => s^2)
    h f (hasDerivAt_const t (s^2)) e u (sq_nonneg _)
  simp only [zero_mul,add_zero] at c
  exact c.div_const s

end KSVacuum.Physical.MicroEuler
