import KSVacuum.EllipticFrame

/-!
# Mass and distance gains for a source vanishing on a ball
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
variable {e f : Site N} {u r : Site N → ℂ} {w : Site N → ℝ}
variable {R α : ℝ} {z : Site N} {v : Nodes N}

def reach (k : ℕ) (a : ℝ) := min a (k:ℝ) / (32*k)

theorem reach_pos (ha : 0 < a) (hk : 0 < k) : 0 < reach k a := by
  unfold reach
  positivity

theorem reach_eq (hk : 0 < k) (a : ℝ) : 32*(k:ℝ)*reach k a = min a (k:ℝ) :=
  mul_div_cancel₀ _ (by positivity)

theorem reach_small (hk : 0 < k) (a : ℝ) : 32*reach k a ≤ 1 := by
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) by positivity)
  linarith only [reach_eq hk a, min_le_right a (k:ℝ)]

def Growth (v : Nodes N) (k : ℕ) (α H : ℝ) (z : Site N) :=
  ∀ x, ‖v x‖ ≤ H * exp (profile k α z x)

def Away (v : Nodes N) (k : ℕ) (z : Site N) (R : ℝ) :=
  ∀ x, v x ≠ 0 → (k:ℝ)*R ≤ (PlaneGrid N).d z x

omit [NeZero N] in
theorem localize (ha : 0 < a) (hk : 0 < k) (l : 64*α ≤ 1) (s : 64*α ≤ a)
    (hp : 0 ≤ H) (b : Growth v k α H z) (d : Away v k z R) (x : Site N) :
    ‖v x‖ ≤ 2*H * exp (-(min a (k:ℝ)*R/64)) * shield (reach k a) z x := by
  have t := shield_pos (reach k a) z x
  by_cases hx : v x = 0
  · rw [hx,norm_zero]
    positivity
  have g : 64*α ≤ min a (k:ℝ) := le_min s (l.trans (by exact_mod_cast hk))
  have m := reach_pos ha hk
  have q : (α/(k:ℝ)) ≤ reach k a/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [g,reach_eq hk a]
  have r : profile k α z x ≤ -(min a (k:ℝ)*R/64) + reach k a * (PlaneGrid N).d x z := by
    rw [Hessian.Grid.flip _ x,profile]
    linarith only [mul_le_mul_of_nonneg_right q ((PlaneGrid N).nonneg z x),
      mul_le_mul_of_nonneg_left (d x hx) m.le,congrArg (fun a => a*R) (reach_eq hk a)]
  apply (b x).trans
  apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr r) hp).trans
  rw [exp_add]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (shield_lower (reach k a) z x) (exp_pos _).le) hp)
  exact le_of_eq (by ring)

theorem Frame.away (p : Frame e f) (ha : 0 < a) (hk : 0 < k)
    (l : 64*α ≤ 1) (s : 64*α ≤ a) (hR : 0 ≤ R)
    (hp : 0 ≤ H) (b : Growth v k α H z) (d : Away v k z R) :
    let u := massiveInv k N a v
    let g := (k:ℝ)*‖u (z+e) - u z‖
    a*g ≤ 128*H ∧ R*a^2*g ≤ 8192*H := by
  let C := 2*H * exp (-(min a (k:ℝ)*R/64))
  let u := massiveInv k N a v
  let g := (k:ℝ)*‖u (z+e) - u z‖
  have cp : 0 ≤ C := by unfold C; positivity
  have t := localize ha hk l s hp b d
  have rp := reach_pos ha hk
  have rs := reach_small hk a
  have rl : 32*(k:ℝ)*reach k a ≤ a := (reach_eq hk _).le.trans (min_le_left _ _)
  have y : a*g ≤ 64*C := by
    rw [mul_comm,← le_div_iff₀ ha]
    exact p.slope ha hk rp.le rs rl z v cp t
  have E := exp_le_one_iff.mpr (show -(min a (k:ℝ)*R/64) ≤ 0 by
    exact neg_nonpos.mpr (by positivity))
  have L : min a (k:ℝ)*R/64 * exp (-(min a (k:ℝ)*R/64)) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
    linarith only [add_one_le_exp (min a (k:ℝ)*R/64)]
  have W : min a (k:ℝ)*R*C ≤ 128*H := by
    unfold C
    linarith only [mul_le_mul_of_nonneg_left L hp]
  change a*g ≤ _ ∧ R*a^2*g ≤ _
  constructor
  · have j : C ≤ 2*H := mul_le_of_le_one_right (by positivity) E
    linarith only [y,j]
  rcases le_total a (k:ℝ) with j|j
  · rw [min_eq_left j] at W
    linarith only [W,mul_le_mul_of_nonneg_left y (mul_nonneg hR ha.le)]
  rw [min_eq_right j] at W
  have m : 4*(k:ℝ)^2*reach k a^2 ≤ a^2 := by
    have i : 2*(k:ℝ)*reach k a ≤ a := by
      linarith only [rl,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) rp.le]
    nlinarith only [pow_le_pow_left₀ (by positivity) i 2]
  have a1 : ‖u (z+e)-u z‖ ≤ 8*C/a^2*shield (reach k a) z z :=
    large_slope (p.equation ha k v) ha (p.barrier rp.le (by linarith) z) cp t (by linarith) m z
  rw [shield_center,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at a1
  unfold g
  linarith only [mul_le_mul_of_nonneg_left a1 (show 0 ≤ R*k by positivity),W,hp]

end KSVacuum.Uneven.Slab.Elliptic
