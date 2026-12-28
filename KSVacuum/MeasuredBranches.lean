import KSVacuum.ChosenEnsemble

/-!
# Measurement records with a failure flag

Each finite record carries an unnormalized state. Squared norm
gives its probability. The dummy vector of norm one can only occur
on records that have zero probability or are discarded.
-/

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace KSVacuum.Measurement

structure Branches (α E : Type) [Fintype α] [NormedAddCommGroup E] where
  u : α → E
  total : ∑ y, ‖u y‖^2 ≤ 1

namespace Branches
variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype α] (b : Branches α E) {v : E} (hv : ‖v‖ = 1) (cost : α → ℝ)

def law : Law (Option α) where
  weight y := y.elim (1-∑ a, ‖b.u a‖^2) (fun a => ‖b.u a‖^2)
  nonneg y := by
    cases y
    · exact sub_nonneg.mpr b.total
    · exact sq_nonneg _
  total := by rw [Fintype.sum_option]; exact sub_add_cancel _ _

def normalized (v x : E) := if x = 0 then v else unitVector x

theorem normalized_unit (hv : ‖v‖ = 1) (x : E) : ‖normalized v x‖ = 1 := by
  by_cases h : x = 0
  · simp [h,normalized,hv]
  rw [normalized,ite_eq_right h,unitVector_unit h]

theorem normalized_mass (v x : E) : ‖x‖^2 * weight v (normalized v x) = weight v x := by
  by_cases h : x = 0
  · simp [h,weight]
  have e : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr h
  rw [normalized,ite_eq_right h,weight,weight,unitVector,inner_smul_right,
    norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,← mul_pow,
    ← mul_assoc,mul_inv_cancel₀ e,one_mul]

def trial (hv : ‖v‖ = 1) (cost : α → ℝ) : Trial (Option α) E where
  law := b.law
  score y := y.elim ⊤ (fun a => cost a)
  state y := y.elim v (fun a => normalized v (b.u a))
  unit y := by
    cases y
    · exact hv
    · exact normalized_unit hv _

theorem ground_eq (hv : ‖v‖ = 1) (θ : ℝ) :
    b.law.mean ((b.trial hv cost).ground v θ) =
      ∑ a, if cost a ≤ θ then weight v (b.u a) else 0 := by
  rw [Law.mean,Fintype.sum_option]
  simp only [Trial.ground,trial,Option.elim_none,Option.elim_some,WithTop.not_top_le_coe,
    ite_false,mul_zero,zero_add,WithTop.coe_le_coe]
  refine sum_congr rfl fun a _ => ?_
  split
  · exact normalized_mass _ _
  exact mul_zero _

theorem loss_eq (hv : ‖v‖ = 1) (θ : ℝ) :
    b.law.mean ((b.trial hv cost).loss v θ) =
      ∑ a, if cost a ≤ θ then ‖b.u a‖^2 - weight v (b.u a) else 0 := by
  rw [Law.mean,Fintype.sum_option]
  simp only [Trial.loss,trial,Option.elim_none,Option.elim_some,WithTop.not_top_le_coe,
    ite_false,mul_zero,zero_add,WithTop.coe_le_coe]
  refine sum_congr rfl fun a _ => ?_
  split
  · change ‖b.u a‖^2 * (1 - weight v (normalized v (b.u a))) = _
    rw [mul_sub,mul_one,normalized_mass]
  exact mul_zero _

end Branches
end KSVacuum.Measurement
