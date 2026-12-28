import KSVacuum.MeasuredBranches

/-!
# State of the measured energy register

A classical readout leaves the system in the corresponding coherent
superposition. The proof expands joint probabilities using Parseval.
It does not require a separate measurement of the energy labels.
-/

noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace KSVacuum.Measurement

variable {E α ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype ι] [Fintype α] (b : OrthonormalBasis ι ℂ E)
  (r : Readout ι α) (x : E) {o : ι} {η : ℝ}

namespace Readout

def branch (y : α) : E :=
  b.repr.symm (WithLp.toLp 2 (fun i => r.prepare (b.repr x) (i,y)))

theorem branch_amplitude (i : ι) (y : α) :
    ⟪b i,r.branch b x y⟫_ℂ = r.f i y * ⟪b i,x⟫_ℂ := by
  rw [← b.repr_apply_apply,branch,LinearIsometryEquiv.apply_symm_apply]
  rw [← b.repr_apply_apply]
  rfl

theorem branch_weight (i : ι) (y : α) :
    weight (b i) (r.branch b x y) = weight (b i) x * (r.law i).weight y := by
  rw [weight,branch_amplitude,norm_mul,mul_pow,mul_comm]
  rfl

theorem branch_total : ∑ y, ‖r.branch b x y‖^2 = ‖x‖^2 := by
  have h (y : α) : ‖r.branch b x y‖^2 = ∑ i, weight (b i) (r.branch b x y) :=
    (b.sum_sq_norm_inner_right _).symm
  simp_rw [h,r.branch_weight b]
  rw [sum_comm]
  simp_rw [← mul_sum,Law.total,mul_one]
  exact b.sum_sq_norm_inner_right x

def branches {x : E} (hx : ‖x‖ ≤ 1) : Branches α E :=
  ⟨r.branch b x,(r.branch_total b x).le.trans (pow_le_one₀ (norm_nonneg _) hx)⟩

theorem marked_weight (P : α → Prop) (i : ι) :
    (∑ y, if P y then weight (b i) (r.branch b x y) else 0) =
      weight (b i) x * (r.law i).prob P := by
  rw [Law.prob_sum,mul_sum]
  exact sum_congr rfl fun y _ => by split; exact r.branch_weight _ _ _ _; rw [mul_zero]

theorem marked_loss (P : α → Prop) (o : ι) :
    (∑ y, if P y then ‖r.branch b x y‖^2-weight (b o) (r.branch b x y) else 0) =
      ∑ i ∈ univ.erase o, weight (b i) x * (r.law i).prob P := by
  simp_rw [← r.marked_weight b x P]
  rw [sum_comm (s := univ.erase o)]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : P y
  · simp only [ite_eq_left h]
    rw [eq_comm,eq_sub_iff_add_eq,sum_erase_add _ _ (mem_univ _)]
    exact b.sum_sq_norm_inner_right _
  simp [h]

theorem loss_bound (P : α → Prop) (hx : ‖x‖ ≤ 1) (he : 0 ≤ η)
    (h : ∀ i, i ≠ o → (r.law i).prob P ≤ η) :
    (∑ y, if P y then ‖r.branch b x y‖^2-weight (b o) (r.branch b x y) else 0) ≤ η := by
  rw [marked_loss]
  apply le_trans (b := ∑ i ∈ univ.erase o, weight (b i) x * η)
  · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i (mem_erase.mp hi).1) (sq_nonneg _)
  rw [← sum_mul]
  apply mul_le_of_le_one_left he
  apply (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
  exact (b.sum_sq_norm_inner_right x).le.trans (pow_le_one₀ (norm_nonneg _) hx)

end Readout
end KSVacuum.Measurement
