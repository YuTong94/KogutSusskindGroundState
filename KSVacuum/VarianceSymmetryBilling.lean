import KSVacuum.VarianceSymmetryActionSub
import KSVacuum.VarianceSymmetryLoss

/-!
# A volume-linear estimate of all listed powers in the action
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

variable {n m l : ℕ} (v : Energy.Lattice) (V : Edge n m l → GroupQ)

variable [NeZero n] [NeZero m] [NeZero l] {B : Entries} {L M : Coefficient d}
  {r : ℕ} {g f : Uneven.AxisMap r} {c : ℝ} (D : Responses g f c) (z : ℝ)
  (p : 0 < α) (a : Series.Admissible A α C) (b : Series.Admissible B α C)


def monomialBill (α : ℝ) (d : ℕ) := Series.cost α d * (2:ℝ)^d

def actionBill (α : ℝ) :=
  (∑ d ∈ Icc 3 10, monomialBill α d) +
    ∑ j ∈ Icc 1 4, ∑ d ∈ Icc 2 (10-2*j), monomialBill α d

include p

theorem monomialBill_nonneg (d : ℕ) : 0 ≤ monomialBill α d :=
  mul_nonneg (Series.cost_pos p).le (by positivity)

theorem actionBill_nonneg : 0 ≤ actionBill α :=
  add_nonneg (sum_nonneg fun _ _ => monomialBill_nonneg p _)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => monomialBill_nonneg p _)

theorem listed_term_bound (h : Controlled H α C) :
    |Series.term H V| ≤ Fintype.card (Vert n m l) * (monomialBill α d * C) :=
  absolute_card fun x => h.estimate (root x) p (full_curvature V)

include a

theorem listed_action_bound (hz : 0 < z) (u : z ≤ 1) :
    |z⁻¹ * higher A V + corrections A z V| ≤
      z⁻¹ * (Fintype.card (Vert n m l) * (actionBill α * C)) := by
  rw [actionBill,add_mul,mul_add,mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos (inv_pos.mpr hz),higher,sum_mul,mul_sum]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hz.le)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro d hd
    obtain ⟨x,y⟩ := mem_Icc.mp hd
    exact listed_term_bound V p (a 0 d (by unfold Local.Listed; omega) (by simp; omega))
  rw [corrections,sum_mul,mul_sum,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  obtain ⟨x,y⟩ := mem_Icc.mp hi
  have w : z^(i-1) ≤ z⁻¹ := (pow_le_one₀ hz.le u).trans ((one_le_inv₀ hz).mpr u)
  rw [abs_mul,abs_of_nonneg (pow_nonneg hz.le _),sum_mul,mul_sum]
  refine (mul_le_mul_of_nonneg_right w (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hz.le))
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro d hd
  obtain ⟨x',y'⟩ := mem_Icc.mp hd
  exact listed_term_bound V p (a i d (by unfold Local.Listed; omega) (by simp; omega))

include b in
theorem action_variation {η E : ℝ} (hη : 0 < η) (e : Series.Admissible (A-B) η E)
    (hz : 0 < z) (u : z ≤ 1) :
    |Series.action D A z V - Series.action D B z V| ≤
      z⁻¹ * (Fintype.card (Vert n m l) * (actionBill η * E)) := by
  rw [action_sub V D z p a b]
  exact listed_action_bound V z hη e hz u

end KSVacuum.Haar.Forest.Rect.Mesh
