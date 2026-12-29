import KSVacuum.RectTensorPair

/-!
# Converting the asymmetric time and space decay to the endpoint radius
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Series

open Atlas Linearized Multiplicative
variable {k n m l r N M T : ℕ}
  (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
  {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (h : Tangent U A)
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
open Energy (Lattice)
variable (v u : Energy.Lattice) (e : Index) (a : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T]
variable {g f : Uneven.AxisMap k} {c γ J K B δ : ℝ} {D : Responses g f c}
open Finset Real
variable {d L : ℕ} {α C : ℝ}
variable {V W : Edge N M T → GroupQ} (I : Slots d) {F : Coefficient d}
variable (w : Index × Index) (Y : Responses g f c)

theorem distance_le : (distance v e : ℝ) ≤ rootDist v e + 1 := by
  let L := max (v.2.1-e.2.2.1).natAbs (v.2.2-e.2.2.2).natAbs + (v.1-e.1).natAbs
  let y := displace v (origin e)
  have q (i : Fin 3) : (y i).natAbs ≤ L := by
    fin_cases i <;> simp [y,displace,origin,L] <;> omega
  have p : distance v e ≤ L+1 := by
    apply Finset.sup_le
    intro i _
    refine max_le ((q i).trans (Nat.le_succ _)) ?_
    change ((advanceAt e.2.1 y 1) i).natAbs ≤ L+1
    by_cases h : i = e.2.1
    · rw [h,advanceAt,Function.update_self]
      have := q e.2.1
      omega
    rw [advanceAt,Function.update_of_ne h]
    exact (q i).trans (Nat.le_succ _)
  unfold rootDist radius
  exact_mod_cast p

theorem encoded_le (s : PairSlot) : (reach v (encode s):ℝ) ≤
    max (rootDist v s.2.1) (rootDist v s.2.2) + 1 := by
  rw [reach_encoded,Nat.cast_max,← max_add_add_right]
  exact max_le_max (distance_le _ _) (distance_le _ _)

theorem pair_weight (p : 0 < γ) (z : PairSlot) :
    weight γ v (encode z) * |tensor Y v (encode z)| ≤
      Real.exp γ * weightedEntries v γ (Y.matrix v) z.2 := by
  rw [encoded,weight,weightedEntries,← mul_assoc,← Real.exp_add]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (pair_le _ _ _) (abs_nonneg _) (Real.exp_pos _).le
  exact (mul_le_mul_of_nonneg_left (encoded_le v z) p.le).trans_eq (by ring)

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
