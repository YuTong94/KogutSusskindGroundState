import KSVacuum.MicroEulerMinimum

/-!
# Short-time classical action in the manuscript normalization
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset

def classicalAction (s : ℝ) (p : RealPath N M) (w : SpeedField N M) :=
  action (s^2) p w / s

def principal (r s : ℝ) (A B : RealField N M) :=
  cost r (s^2) A B / s

variable {r s : ℝ} {A B : RealField N M} (u : Short r) (p : 0 < s)
  (b : s < r) (a : ∀ e, ‖A e‖ = 1) (d : ∀ e, ‖B e‖ = 1) (l : ‖embedL‖ * ‖B-A‖ < r/4)
include u p b a d l

theorem physical_near : Near r A B (uniform N M (s^2)) := by
  refine ⟨u.toSmall,a,d,l,lt_of_le_of_lt ?_ (pow_lt_pow_left₀ b p.le (by norm_num : 2 ≠ 0))⟩
  apply (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr
  intro x
  rw [uniform,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

theorem classical_minimum :
    let P := trajectory r A B (uniform N M (s^2))
    let W := tangent r A B (uniform N M (s^2))
    Competitor A B P (extend W) ∧ principal r s A B = classicalAction s P (extend W) ∧
      ∀ v z, Competitor A B v z →
        principal r s A B ≤ classicalAction s v z ∧
        (classicalAction s v z ≤ principal r s A B → v = P) := by
  have h := physical_near u p b a d l
  refine ⟨h.competitor u,rfl,fun v z k => ⟨?_,?_⟩⟩
  · exact div_le_div_of_nonneg_right (h.minimum u (sq_nonneg s) k) p.le
  exact fun e => h.unique u (sq_nonneg s) k ((div_le_div_iff_of_pos_right p).mp e)

end KSVacuum.Physical.MicroEuler
