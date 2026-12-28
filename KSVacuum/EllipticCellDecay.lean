import KSVacuum.EllipticCellBound

/-!
# Decay of the three restricted curvatures at an output cell
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t α H : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}
variable {β : ℝ} {z : Site N}
variable (hc : 0 < c) (e : scale c ≤ B)
variable [NeZero T] (i : Link m)
variable {H' : ℝ}

theorem sites_inside (h : g.Repeats m N) (p : f.Repeats m N) (x : Site m) :
    cellSites g f N x ⊆ box k 4 (anchor g f N x) := by
  intro z q
  rw [cell_mem] at q
  rw [mem_box,Hessian.Grid.flip,← q,mul_comm]
  exact cell_near h p z

include h p' in
omit [NeZero T] in
theorem restrict_bound (w : Rate B α) (d : Fin T) (x : Site m) (v : Nodes N)
    (u : Local v k α 4 (H*exp (-α*timeDistance d)) (anchor g f N i.2)) :
    ‖cut (cellSites g f N x) v‖ ≤ H * exp (-(α * travel i x d)) := by
  apply (cut_mono (sites_inside h.toRepeats p'.toRepeats x) v).trans
  rw [travel,mul_add]
  apply point_weighted (norm_nonneg _) (coarse_profile_lower h p' w.pos.le _ _)
  rw [← neg_mul]
  exact u _

def localCost (B : ℝ) := (coverCost + 16*exp 1)*columnCost B

theorem localCost_nonneg (p : 0 < B) : 0 ≤ localCost B :=
  mul_nonneg (add_nonneg coverCost_pos.le (by positivity)) (columnCost_nonneg p)

theorem cell_curvature (w : Rate B α) (u : α ≤ jointExponent B)
    (v : ColumnMass g m N) (b : ColumnMass f m N) (d : Fin T) (x : Site m) :
    let S := sampled h p' hc e i 0 (T := T)
    Curvature k c (cellSites g f N x) (S d) (S (d-1))
      (localCost B * exp (-(α * travel i x d))) := by
  have hk : 0 < k := lt_of_lt_of_le (by norm_num) g.large
  have p : 1 ≤ (k:ℝ)*1 := by rw [mul_one]; exact_mod_cast hk
  have e₁ := columnCost_nonneg w.positive
  have e₂ := coverCost_pos
  have e₃ := exp_pos (-α * (timeDistance d:ℝ))
  constructor
  · intro t ht
    have a := (column_bounds h p' hc e i w u v b d ht).1 p le_rfl
    have q := a.four (mul_one (k:ℝ)) le_rfl hk w
    simp only [loss,inv_one,log_one,add_zero,mul_one] at q
    apply restrict_bound h p' i w d
    apply q.mono
    rw [localCost,add_mul,add_mul,← mul_assoc]
    exact le_add_of_nonneg_right (by positivity)
  intro t ht a ha
  have q := (column_bounds h p' hc e i w u v b d ht).2 a
  rw [column_velocity h p' hc e i d ht ha] at q
  have t' := q.local_four (mul_nonneg e₁ e₃.le) le_rfl p hk w
  rw [mul_one,mul_one] at t'
  apply restrict_bound h p' i w d
  apply t'.mono
  rw [localCost,add_mul,add_mul,← mul_assoc]
  exact le_add_of_nonneg_left (by positivity)

end KSVacuum.Uneven.Slab.Elliptic
