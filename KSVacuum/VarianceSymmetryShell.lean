import KSVacuum.VarianceSymmetryTail
import KSVacuum.HessianShell

/-!
# Summing all cover labels by endpoint radius with no period-dependent factor
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {I : Type} {u : Filter I} {j d : ℕ} {α C : ℝ}
  {F : I → Coefficient d} {H : Coefficient d} {G : I → Entries} {A : Entries}

variable (v : Energy.Lattice) (s : Finset (Slots d))

theorem slot_count (L d : ℕ) :
    (slotLists v L d).card = (9*(2*L+1)^3)^d := by
  have a (x : ℤ) : (Icc (x-L) (x+L)).card = 2*L+1 := by rw [Int.card_Icc]; omega
  simp only [slotLists,Fintype.card_piFinset,slotWindow,card_product,card_univ,
    Fintype.card_fin,a,prod_const]
  ring

theorem slot_growth (L : ℕ) :
    ((s.filter (fun q => reach v q = L)).card:ℝ) ≤ (72:ℝ)^d * (1+L : ℝ)^(3*d) := by
  have u : s.filter (fun q => reach v q = L) ⊆ slotLists v L d :=
    fun q h => slotList_of_reach v q (mem_filter.mp h).2.le
  refine (Nat.cast_le.mpr (card_le_card u)).trans ?_
  rw [slot_count,pow_mul,← mul_pow]
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  have b : (2:ℝ)*L+1 ≤ 2*(1+L) := by linarith
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b 3)
    (by norm_num : (0:ℝ) ≤ 9)).trans_eq (by ring)

def slotPrice (α : ℝ) (d : ℕ) :=
  (72:ℝ)^d * Local.cost (α/2) (3*d) * (1-exp (-(α/2)))⁻¹

theorem slotPrice_nonneg (p : 0 < α) (d : ℕ) : 0 ≤ slotPrice α d := by
  have q := Local.cost_pos (half_pos p) (3*d)
  have t : 0 < 1-exp (-(α/2)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  unfold slotPrice
  positivity

theorem slot_shell (p : 0 < α) :
    ∑ q ∈ s, exp (-α * reach v q) ≤ slotPrice α d := by
  have a : ∀ q ∈ s, reach v q ∈ range (s.sup (reach v)+1) :=
    fun q h => mem_range.mpr (Nat.lt_succ_of_le (le_sup h))
  have u := Local.cost_pos (half_pos p) (3*d)
  have t : exp (-(α/2)) < 1 := exp_lt_one_iff.mpr (by linarith)
  have b (L : ℕ) : ∑ q ∈ s with reach v q = L, exp (-α * reach v q) ≤
      (72:ℝ)^d * Local.cost (α/2) (3*d) * exp (-(α/2))^L := by
    have e : ∑ q ∈ s with reach v q = L, exp (-α * reach v q) =
        ((s.filter (fun q => reach v q = L)).card:ℝ) * exp (-α * L) := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl (fun q h => by rw [(mem_filter.mp h).2])
    rw [e]
    refine (mul_le_mul_of_nonneg_right (slot_growth v s L) (exp_pos _).le).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Local.polynomial (half_pos p) (3*d) (Nat.cast_nonneg L)) (by positivity))
      (exp_pos _).le).trans_eq ?_
    rw [← mul_assoc,mul_assoc ((72:ℝ)^d * _),← exp_add,← exp_natCast_mul]
    ring_nf
  rw [← sum_fiberwise_of_maps_to a]
  refine (sum_le_sum fun L _ => b L).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (Local.geometric_sum (exp_pos _).le t _) (by positivity)

end KSVacuum.Haar.Forest.Rect.Mesh
