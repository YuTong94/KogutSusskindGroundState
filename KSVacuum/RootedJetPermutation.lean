import KSVacuum.RootedJetMixed

/-!
# Cancelling the Taylor factorial by permutation symmetry of the input entries
-/

noncomputable section
open Filter Topology Metric Finset
open scoped ContDiff Classical Quaternion
namespace KSVacuum.Haar.Forest.Rect.Jets

open Atlas TreeChart TreeChart.Series Perturbed.Variance.Roots
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N M T d r : ℕ} {α C : ℝ} {P : Coefficient d}
  {u : E} {W : E → Edge N M T → GroupQ}
  (h : ∀ n, ∃ D, ∀ e, Link n (fun t => W t e) D)
  (v : Energy.Lattice) (s : Controlled P α C) (p : 0 < α) (z : W u = 1)

def reorderSlots (σ : Equiv.Perm (Fin d)) : Equiv.Perm (Slots d) where
  toFun I := I ∘ σ.symm
  invFun I := I ∘ σ
  left_inv I := by ext i <;> simp
  right_inv I := by ext i <;> simp

variable {K : Fin d → Series.Slot → ℝ} {b a : ℝ}
  (e : ∀ I (σ : Equiv.Perm (Fin d)), P v (I ∘ σ) = P v I)
  (q : HasSum (fun I => P v I * ∏ i, K i (I i)) b)

include e q

theorem permute_term (σ : Equiv.Perm (Fin d)) :
    HasSum (fun I => P v I * ∏ i, K (σ i) (I i)) b := by
  refine ((reorderSlots σ).hasSum_iff.mpr q).congr_fun ?_
  intro I
  change _ = P v (I ∘ σ.symm) * ∏ i, K i (I (σ.symm i))
  rw [e,← Equiv.prod_comp σ (fun i => K i (I (σ.symm i)))]
  simp only [Equiv.symm_apply_apply]

theorem permute_all :
    HasSum (fun I => P v I * ∑ σ : Equiv.Perm (Fin d), ∏ i, K (σ i) (I i))
      ((d.factorial:ℝ)*b) := by
  have h : HasSum
      (fun I => ∑ σ : Equiv.Perm (Fin d), P v I * ∏ i, K (σ i) (I i))
      (∑ _ : Equiv.Perm (Fin d), b) :=
    hasSum_sum fun σ _ => permute_term v e q σ
  simpa only [← mul_sum,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul] using h

theorem normalize_slots
    (h : HasSum (fun I => P v I * ∑ σ : Equiv.Perm (Fin d), ∏ i, K (σ i) (I i)) a) :
    a / (d.factorial:ℝ) = b := by
  rw [h.unique (permute_all v e q)]
  exact mul_div_cancel_left₀ b (by positivity)

end KSVacuum.Haar.Forest.Rect.Jets
