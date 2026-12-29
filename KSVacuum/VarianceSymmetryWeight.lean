import KSVacuum.VarianceSymmetryLabels

/-!
# Pointwise domination of the normalized box coefficients with a cover weight
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian.Coordinates
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {n m l L d : ℕ} (v : Energy.Lattice)

variable [NeZero n] [NeZero m] [NeZero l]
  (F : Energy.Lattice → (Edge n m l → Color) → ℝ)
  (q : Slots d) {α β C R : ℝ} {K : ℕ → ℝ}


theorem slot_impulse (h : jetTensor (treePick n m l L) F d v q ≠ 0) :
    jetTensor (treePick n m l L) F d v q =
      linkEntry (F v) (slotLabels n m l q) / (d.factorial : ℝ) := by
  have a (i : Fin d) : treePick n m l L v (q i).1 = some (linkAt n m l (q i).1) := by
    unfold treePick
    split
    · rfl
    rename_i u
    exact False.elim (h (jetTensor_missing _ _ _ _ _ i (by simp [treePick,u])))
  have f : (fun i => insertColour (treePick n m l L v (q i).1) (axis (q i).2)) =
      impulse ∘ slotLabels n m l q := by
    funext i e
    by_cases he : e = linkAt n m l (q i).1
    · simp [a,insertColour,impulse,slotLabels,he]
    simp [a,insertColour,impulse,slotLabels,he,Ne.symm he]
  rw [jetTensor,f]
  rfl

omit [NeZero n] [NeZero m] [NeZero l] in
theorem observed_nonneg (x : Vert n m l) {D : ℝ} (h : 0 ≤ D) (β : ℝ)
    (j : Fin d → Label n m l) :
    0 ≤ observedPrice x D β j := by
  unfold observedPrice majorant
  positivity

variable (p : FitsWindow n m l L)
include p

theorem slot_weight (b : 0 ≤ β) (a : β ≤ 2*α) (u : reach v q ≤ L) :
    weight β v q ≤ exp β * exp (2*α * reachLabel (project n m l v) (slotLabels n m l q)) := by
  rw [weight,← exp_add,exp_le_exp]
  have y : (reach v q : ℝ) ≤ reachLabel (project n m l v) (slotLabels n m l q) + (1:ℝ) := by
    exact_mod_cast slotLabels_reach v p q u
  refine (mul_le_mul_of_nonneg_left y b).trans ?_
  rw [mul_add,mul_one,add_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right a (by positivity))

theorem tree_weighted (h : Influence (project n m l v) R α C K (F v)) (hd : 0 < d)
    (b : 0 ≤ β) (a : β ≤ 2*influenceExponent α d) :
    weight β v q * |jetTensor (treePick n m l L) F d v q| ≤
      exp β * observedPrice (project n m l v) (componentPrice C R α K d)
        (influenceExponent α d) (slotLabels n m l q) := by
  by_cases u : jetTensor (treePick n m l L) F d v q = 0
  · rw [u,abs_zero,mul_zero]
    exact mul_nonneg (exp_pos _).le (observed_nonneg _ (h.price_nonneg d) _ _)
  have s : |jetTensor (treePick n m l L) F d v q| ≤ |linkEntry (F v) (slotLabels n m l q)| := by
    rw [slot_impulse v F q u,abs_div,abs_of_nonneg (by positivity : 0 ≤ (d.factorial:ℝ))]
    exact div_le_self (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos d)
  have t := s.trans (h.dominates hd _)
  have w := slot_weight v q p b a (tensor_slots v L F d q u).2
  exact (mul_le_mul w t (abs_nonneg _) (by positivity)).trans_eq (by rw [mul_assoc]; rfl)

end KSVacuum.Haar.Forest.Rect.Mesh
