import KSVacuum.EllipticSquares

/-!
# Translation of growth bounds and splitting at twice the observed radius
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
variable {e f : Site N} {u r : Site N → ℂ} {w : Site N → ℝ}
variable {R α : ℝ} {z : Site N} {v : Nodes N}
variable {c p B : ℝ}
variable {x y : Site N}

omit [NeZero N] in
theorem triangle (p : 0 ≤ α) (k : ℕ) (z x y : Site N) :
    profile k α z y ≤ profile k α z x + profile k α x y := by
  unfold profile
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ((PlaneGrid N).tri ..) (by positivity)

theorem profile_box (p : 0 ≤ α) (hk : 0 < k) (h : x ∈ box k R z) :
    profile k α z x ≤ α*R := by
  rw [profile]
  apply (mul_le_mul_of_nonneg_left (mem_box.mp h) (by positivity : 0 ≤ α/k)).trans_eq
  field_simp

omit [NeZero N] in
theorem Growth.move (g : Growth v k α H z) (hp : 0 ≤ H) (p : 0 ≤ α) (x : Site N) :
    Growth v k α (H * exp (profile k α z x)) x := by
  intro y
  rw [mul_assoc,← exp_add]
  exact (g y).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (triangle p k z x y)) hp)

theorem Growth.in_box (g : Growth v k α H z) (hp : 0 ≤ H) (r : Rate B α)
    (hk : 0 < k) (l : R ≤ 2) (h : x ∈ box k R z) : ‖v x‖ ≤ H * exp 1 := by
  apply (g x).trans
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) hp
  apply (profile_box r.pos.le hk h).trans
  linarith only [r.pos,r.small,mul_le_mul_of_nonneg_left l r.pos.le]

omit [NeZero N] in
theorem Growth.outside (g : Growth v k α H z) (hp : 0 ≤ H) (S : Finset (Site N)) :
    Growth (v-cut S v) k α H z := by
  intro y
  rw [PiLp.sub_apply,cut_at]
  split
  · rw [sub_self,norm_zero]
    positivity
  rw [sub_zero]
  exact g _

theorem outside_away (v : Nodes N) (h : x ∈ box k R z) :
    Away (v - cut (box k (2*R) z) v) k x R := by
  intro y q
  have b : y ∉ box k (2*R) z := by
    intro t
    apply q
    rw [PiLp.sub_apply,cut_at,ite_eq_left t,sub_self]
  rw [mem_box,not_le] at b
  linarith only [(PlaneGrid N).tri z x y,mem_box.mp h,b]

theorem growth_outside (g : Growth v k α H z) (hp : 0 ≤ H) (r : Rate B α)
    (hk : 0 < k) (l : R ≤ 1) (h : x ∈ box k R z) :
    Growth (v-cut (box k (2*R) z) v) k α (H*exp 1) x := by
  intro y
  apply ((g.outside hp _).move hp r.pos.le x y).trans
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) hp
  apply (profile_box r.pos.le hk h).trans
  linarith only [r.pos,r.small,mul_le_mul_of_nonneg_left l r.pos.le]

end KSVacuum.Uneven.Slab.Elliptic
