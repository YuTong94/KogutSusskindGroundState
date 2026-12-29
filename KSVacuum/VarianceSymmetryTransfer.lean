import KSVacuum.VarianceSymmetryDifference
import KSVacuum.VarianceSymmetryBilling
import KSVacuum.RectMarginDepth

/-!
# Fourth-order comparison of the finite and cover actions with a separate scalar estimate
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

variable {k T : ℕ} {ν δ E U s t : ℝ}
  (hk : 0 < k) (hz : 0 < z) (u₀ : k*z ≤ 1)
  (hν : 0 < ν) (hδ : 0 < δ) (m₀ : ν ≤ entryRate α δ)
  (hT : logBox ν z ≤ T) (h : EntryClose A B T δ E)


def transferPrice (k : ℕ) (α C E : ℝ) :=
  actionBill (α/4) * differencePrice α C E / k

theorem transferPrice_nonneg (k : ℕ) (C E : ℝ) (p : 0 < α) : 0 ≤ transferPrice k α C E :=
  div_nonneg (mul_nonneg (actionBill_nonneg (by positivity)) (differencePrice_nonneg ..))
    (Nat.cast_nonneg k)

include hz hν hT in
theorem logWindow_five (g : ν ≤ δ) : exp (-δ*T) ≤ z^5 := by
  refine le_trans (exp_le_exp.mpr ?_) (logBox_exp hν hz)
  rw [neg_mul,neg_mul,neg_le_neg_iff]
  exact mul_le_mul g (Nat.cast_le.mpr hT) (Nat.cast_nonneg _) (hν.le.trans g)

include hz hν hT in
theorem scalar_four (g : ν ≤ δ) (N : ℕ) (hU : 0 ≤ U)
    (b : |s-t| ≤ U*N*exp (-δ*T)/z) : |s-t| ≤ U*N*z^4 := by
  refine b.trans (div_le_iff₀ hz |>.mpr ?_)
  rw [mul_assoc _ (z^4),← pow_succ]
  exact mul_le_mul_of_nonneg_left (logWindow_five z hz hν hT g) (by positivity)

include p a b hk hz u₀ hν m₀ hT h

theorem EntryClose.action_four :
    |Series.action D A (k*z) V - Series.action D B (k*z) V| ≤
      transferPrice k α C E * Fintype.card (Vert n m l) * z^4 := by
  have y : 0 < (k:ℝ) * z := by positivity
  have c := differencePrice_nonneg α C E
  have g := actionBill_nonneg (by positivity : 0 < α/4)
  refine (action_variation V D (k*z) p a b (by positivity : 0 < α/4)
    (h.difference p a b) y u₀).trans ?_
  have e := logWindow_five z hz hν hT m₀
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left e c) g) (Nat.cast_nonneg (Fintype.card (Vert n m l))))
    (inv_nonneg.mpr y.le)).trans_eq ?_
  rw [transferPrice]
  field_simp

include hδ in
theorem EntryClose.transfer_four (hU : 0 ≤ U)
    (s₀ : |s-t| ≤ U * Fintype.card (Vert n m l) * exp (-δ*T)/z) :
    |(s - Series.action D A (k*z) V) - (t - Series.action D B (k*z) V)| ≤
      (U + transferPrice k α C E) * Fintype.card (Vert n m l) * z^4 := by
  have g : ν ≤ δ := m₀.trans ((half_le_self (lt_min p hδ).le).trans (min_le_right ..))
  rw [sub_sub_sub_comm,add_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add (scalar_four z hz hν hT g _ hU s₀)
    (h.action_four V D z p a b hk hz u₀ hν m₀ hT))

end KSVacuum.Haar.Forest.Rect.Mesh
