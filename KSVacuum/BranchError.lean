import KSVacuum.RankingBounds

/-!
# Joint errors from a perturbation of the measured vector

An error δ on the state with all records included costs at most 4δ
in the joint mass of low records and excited energy. The bound does
not depend on the dimension or the number of records.
-/

noncomputable section
open Finset
open scoped InnerProductSpace Classical
namespace KSVacuum.Measurement.Branches

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype α] (b c : Branches α E) {δ : ℝ}

def Near (δ : ℝ) := ∑ a, ‖b.u a - c.u a‖^2 ≤ δ^2

omit [InnerProductSpace ℂ E] in
theorem mixed (hd : 0 ≤ δ) (h : b.Near c δ) (d : Branches α E) :
    ∑ a, ‖b.u a - c.u a‖*‖d.u a‖ ≤ δ := by
  apply le_of_sq_le_sq _ hd
  apply (sum_mul_sq_le_sq_mul_sq univ (fun a => ‖b.u a - c.u a‖) (fun a => ‖d.u a‖)).trans
  exact (mul_le_of_le_one_right (sum_nonneg fun _ _ => sq_nonneg _) d.total).trans h

omit [InnerProductSpace ℂ E] in
theorem difference (hd : 0 ≤ δ) (h : b.Near c δ) (P : α → Prop) {f : E → ℝ}
    (hf : ∀ x y, |f x-f y| ≤ ‖x-y‖*(‖x‖+‖y‖)) :
    |(∑ a, if P a then f (b.u a) else 0) - ∑ a, if P a then f (c.u a) else 0| ≤ 2*δ := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [two_mul]
  apply le_trans _ (add_le_add (mixed b c hd h b) (mixed b c hd h c))
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_add]
  by_cases e : P a
  · rw [ite_eq_left e,ite_eq_left e]
    exact hf _ _
  rw [ite_eq_right e,ite_eq_right e,sub_zero,abs_zero]
  positivity

omit [InnerProductSpace ℂ E] in
theorem sq_bound (x y : E) :
    |‖x‖^2-‖y‖^2| ≤ ‖x-y‖*(‖x‖+‖y‖) := by
  rw [sq_sub_sq,mul_comm,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)

theorem weight_bound {v : E} (hv : ‖v‖ = 1) (x y : E) :
    |weight v x-weight v y| ≤ ‖x-y‖*(‖x‖+‖y‖) := by
  have k (z : E) : ‖⟪v,z⟫_ℂ‖ ≤ ‖z‖ := (norm_inner_le_norm _ _).trans_eq (by rw [hv,one_mul])
  apply (sq_bound ⟪v,x⟫_ℂ ⟪v,y⟫_ℂ).trans
  rw [← inner_sub_right]
  exact mul_le_mul (k _) (add_le_add (k _) (k _)) (by positivity) (by positivity)

theorem close (hd : 0 ≤ δ) (h : b.Near c δ) (cost : α → ℝ) {v : E} (hv : ‖v‖ = 1) :
    Spectrum.Close v (b.trial hv cost) (c.trial hv cost) (4*δ) := by
  have e (θ : ℝ) := difference b c hd h (fun a => cost a ≤ θ) (weight_bound hv)
  constructor
  · intro θ
    change b.law.mean _ - _ ≤ c.law.mean _
    rw [ground_eq,ground_eq]
    linarith only [hd,(abs_le.mp (e θ)).2]
  intro θ
  change c.law.mean _ ≤ b.law.mean _ + _
  rw [loss_eq,loss_eq]
  have sub (P : Prop) (x y : ℝ) : (if P then x-y else 0) =
      (if P then x else 0) - (if P then y else 0) := by split <;> simp
  simp_rw [sub,sum_sub_distrib]
  have u := difference b c hd h (fun a => cost a ≤ θ) (f := fun x => ‖x‖^2) sq_bound
  linarith only [(abs_le.mp u).1,(abs_le.mp (e θ)).2]

end KSVacuum.Measurement.Branches
