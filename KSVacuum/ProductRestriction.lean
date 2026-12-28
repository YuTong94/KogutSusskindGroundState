import KSVacuum.ConditionalTail

/-!
# Product-ball retention without requiring a small global failure probability
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

def region (s : Finset I) (R : ℝ) : Set (I → ℝ) := {x | ∀ i ∈ s, |x i| ≤ R}

omit [Fintype I] in
theorem region_insert (s : Finset I) (R : ℝ) (i : I) :
    region (insert i s) R = cut (region s R) i R := by
  ext x
  simp [cut,region,and_comm]

omit [Fintype I] [DecidableEq I] in
theorem region_empty (R : ℝ) : region (∅ : Finset I) R = Set.univ := by
  ext x
  simp [region]

omit [Fintype I] in
theorem measurable_region (s : Finset I) (R : ℝ) : MeasurableSet (region s R) := by
  induction s using Finset.induction_on with
  | empty => rw [region_empty]; exact MeasurableSet.univ
  | @insert i t _ e =>
    rw [region_insert]
    exact cut_measurable e _ _

omit [Fintype I] in
theorem free_region (e : i ∉ s) (R : ℝ) : Free i (region s R) := by
  refine ⟨measurable_region ..,?_⟩
  intro x hx t j hj
  have n : j ≠ i := fun h => e (h ▸ hj)
  simpa [n] using hx j hj

omit [DecidableEq I] in
theorem region_univ (hr : 0 ≤ R) :
    region (univ : Finset I) R = Metric.closedBall 0 R := by
  ext x
  simp [region,Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hr]

theorem Potential.product (h : Potential L V) (hz : 0 < z) (hr : 0 ≤ R)
    (hl : 4*L*z ≤ R) (hu : loss z R ≤ 1) (s : Finset I) :
    (1-loss z R)^s.card * (∫ x, weight z V x) ≤ ∫ x in region s R, weight z V x := by
  induction s using Finset.induction_on with
  | empty => simp [region_empty]
  | @insert i t e w =>
    rw [region_insert,card_insert_of_notMem e,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left w (sub_nonneg.mpr hu)).trans
      ((free_region e R).retain h hz hr hl)

end KSVacuum.Perturbed
