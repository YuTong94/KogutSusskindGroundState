import KSVacuum.EllipticFaces

/-!
# Exponentially weighted absolute row bounds for intermediate circulations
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
variable (i : Link m)
variable {r l : ℕ} [NeZero l] [NeZero T] {R : ℝ} (D' : Readback r N l)
open Hessian
variable {x : Site m} {j' : Site l} {C : ℝ}

include h p' in
omit [NeZero T] in
theorem cell_distance (w : Rate B α) (j : Site l) (d : Fin T)
    (a : (PlaneGrid N).d (D'.root j) (anchor g f N x) ≤ 4*k) :
    α * travel i x d ≤ α * separation k (anchor g f N i.2) (D'.root j) d + 1 := by
  have b := coarse_profile_lower h p' w.pos.le i.2 x
  have u := profile_across g f (anchor g f N i.2) w.pos.le x (D'.root j) a
  have q : α * (PlaneGrid m).d i.2 x ≤
      profile k α (anchor g f N i.2) (D'.root j) + 1 := by
    linarith [le_abs_self (coarseProfile g f α (anchor g f N i.2) x -
      profile k α (anchor g f N i.2) (D'.root j)),w.small,w.pos]
  rw [travel,separation,mul_add,mul_add,← mul_div_assoc,← div_mul_eq_mul_div]
  unfold profile at q
  linarith only [q]

include h p' in
theorem cell_sum (w : Rate B α) (j : Site l)
    (a : (PlaneGrid N).d (D'.root j) (anchor g f N x) ≤ 4*k)
    (p : 0 ≤ C) (v : Fin T → Link m → ℂ)
    (b : ∀ d i, ‖v d i‖ ≤ C * exp (-(α * separation k (anchor g f N i.2) (D'.root j) d))) :
    ∑ d, ∑ i, exp (α/2 * travel i x d) * ‖v d i‖ ≤ C * exp 1 * shellPrice α := by
  apply sum_decay w.pos x _ (by positivity)
  intro d i
  apply (b d i).trans
  rw [mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by linarith [cell_distance h p' i D' w j d a])) p

def faceCost (B α : ℝ) := (spaceCost B + timeCost B) * exp 1 * shellPrice α

theorem shellPrice_nonneg (p : 0 < α) : 0 ≤ shellPrice α :=
  mul_nonneg (mul_nonneg (by norm_num) (price_nonneg (by norm_num) p _))
    (price_nonneg (by norm_num) p _)

theorem faceCost_nonneg (w : Rate B α) : 0 ≤ faceCost B α :=
  mul_nonneg (mul_nonneg (add_nonneg (spaceCost_nonneg w.positive)
    (timeCost_nonneg w.positive)) (exp_pos _).le) (shellPrice_nonneg w.pos)

theorem space_rows (w : Rate B α) (u : α ≤ jointExponent B)
    (v : ColumnMass g m N) (b : ColumnMass f m N) (s : Level k r R)
    (a : (PlaneGrid N).d (D'.root j') (anchor g f N x) ≤ 4*k)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∑ d : Fin T, ∑ i, exp (α/2 * travel i x d) * ‖spaceEntry h p' hc e D' j' t d i‖ ≤
      faceCost B α * R^2 * loss R := by
  have q := loss_pos s.base s.le
  have p := spaceCost_nonneg w.positive
  apply (cell_sum h p' D' w j' a (by positivity) (spaceEntry h p' hc e D' j' t)
    (fun d i => space_entry_bound h p' hc e i D' w u v b s j' d ht)).trans
  unfold faceCost
  have m := timeCost_nonneg w.positive
  have n := shellPrice_nonneg w.pos
  exact le_add_of_nonneg_right (show 0 ≤ timeCost B*exp 1*shellPrice α*R^2*loss R by positivity)
    |>.trans_eq (by ring)

theorem time_rows (w : Rate B α) (u : α ≤ jointExponent B)
    (v : ColumnMass g m N) (b : ColumnMass f m N) (s : Level k r R)
    (a : (PlaneGrid N).d (D'.root j') (anchor g f N x) ≤ 4*k)
    {q : Fin 3} (wq : q ≠ 2) (ht : 0 ≤ t) (he : t+R ≤ 1) :
    ∑ d : Fin T, ∑ i, exp (α/2 * travel i x d) * ‖timeEntry h p' hc e D' j' R t q d i‖ ≤
      faceCost B α * R^2 := by
  have p := timeCost_nonneg w.positive
  apply (cell_sum h p' D' w j' a (by positivity) (timeEntry h p' hc e D' j' R t q)
    (fun d i => time_entry_bound h p' hc e i D' w u v b s j' d wq ht he)).trans
  unfold faceCost
  have m := spaceCost_nonneg w.positive
  have n := shellPrice_nonneg w.pos
  exact le_add_of_nonneg_right (show 0 ≤ spaceCost B*exp 1*shellPrice α*R^2 by positivity)
    |>.trans_eq (by ring)

end KSVacuum.Uneven.Slab.Elliptic
