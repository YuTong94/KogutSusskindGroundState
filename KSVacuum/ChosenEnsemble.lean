import KSVacuum.LeastEstimate

/-!
# The selected register, conditional on some successful preparation

The ground mass bound controls the probability of a successful flag
and the mean overlap after normalizing the law on those records.
-/

noncomputable section
open Finset
open scoped Classical
namespace KSVacuum.Measurement.Trial

variable {E α κ : Type} [NormedAddCommGroup E] [Fintype α] [Fintype κ] [Nonempty κ]
  (w : κ → Trial α E)

def flag := (records w).prob (pass w)

theorem flag_le : flag w ≤ 1 := Law.prob_le_one _ _

variable [InnerProductSpace ℂ E]

def chosen (h : 2/3 ≤ flag w) : Ensemble (κ → α) E where
  law := (records w).given (pass w) ((by norm_num : (0:ℝ) < 2/3).trans_le h)
  state := output w
  unit := output_unit w
  flag := flag w
  lower := h
  upper := flag_le w

variable (v : E)

theorem flag_bound (hv : ‖v‖ = 1) : (records w).mean (jointWeight w v) ≤ flag w := by
  apply Law.mean_mono
  intro y
  unfold jointWeight
  split
  · exact overlap_le hv (output_unit w y)
  rfl

theorem chosen_joint (h : 2/3 ≤ flag w) :
    flag w * (chosen w h).overlap v = (records w).mean (jointWeight w v) :=
  (records w).given_mean (pass w) ((by norm_num : (0:ℝ) < 2/3).trans_le h)
    (fun y => weight v (output w y))

theorem chosen_lower (h : 2/3 ≤ flag w) :
    (records w).mean (jointWeight w v) ≤ (chosen w h).overlap v := by
  rw [← chosen_joint w v h]
  apply mul_le_of_le_one_left _ (flag_le w)
  exact (chosen w h).law.le_mean (fun _ => sq_nonneg _)

theorem bound (hv : ‖v‖ = 1) (θ : ℝ) (i : κ) {δ η : ℝ}
    (h : 1-δ ≤ (w i).law.mean ((w i).ground v θ))
    (k : ∀ j, (w j).law.mean ((w j).loss v θ) ≤ η) :
    1-δ-Fintype.card κ*η ≤ (records w).mean (jointWeight w v) := by
  apply le_trans _ (expected w v θ hv i)
  exact sub_le_sub h ((sum_le_sum (fun j _ => k j)).trans_eq (by simp))

theorem warm (hv : ‖v‖ = 1) (h : 9/10 ≤ (records w).mean (jointWeight w v)) :
    ∃ a : 2/3 ≤ flag w, 9/10 ≤ (chosen w a).overlap v :=
  ⟨(by norm_num : (2:ℝ)/3 ≤ 9/10).trans (h.trans (flag_bound w v hv)),h.trans (chosen_lower w v _)⟩

end KSVacuum.Measurement.Trial
