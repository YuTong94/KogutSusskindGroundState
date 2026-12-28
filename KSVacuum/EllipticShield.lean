import KSVacuum.EllipticCosh

/-!
# A smooth upper comparison for the exponential of the periodic distance
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
variable {e f : Site N} {u r : Site N → ℂ} {w : Site N → ℝ}
open Hessian

def shield (δ : ℝ) (z x : Site N) := bump δ z.1 x.1 + bump δ z.2 x.2

omit [NeZero N]

theorem shield_pos (δ : ℝ) (z x : Site N) : 0 < shield δ z x :=
  add_pos (bump_pos ..) (bump_pos ..)

theorem shield_center (δ : ℝ) (z : Site N) : shield δ z z = 2 := by
  simp [shield,bump,Grid.zero]
  norm_num

theorem plane_max (x z : Site N) :
    (PlaneGrid N).d x z = max ((Grid.cycle N).d x.1 z.1) ((Grid.cycle N).d x.2 z.2) := by
  simp only [Grid.d,PlaneGrid,Grid.box,Nat.cast_max]

theorem shield_lower (δ : ℝ) (z x : Site N) :
    exp (δ*(PlaneGrid N).d x z) ≤ 2*shield δ z x := by
  have q (r : ℝ) : exp (δ*r) ≤ 2*cosh (δ*r) := by
    rw [cosh_eq]
    linarith only [exp_pos (-(δ*r))]
  rw [plane_max]
  unfold shield
  rcases le_total ((Grid.cycle N).d x.1 z.1) ((Grid.cycle N).d x.2 z.2) with a|a
  · rw [max_eq_right a]
    exact (q _).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (bump_pos ..).le) (by norm_num))
  rw [max_eq_left a]
  exact (q _).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (bump_pos ..).le) (by norm_num))

theorem shield_shift (p : 0 ≤ δ) (z x y : Site N) {s : ℝ} (q : (PlaneGrid N).d y x ≤ s) :
    shield δ z y ≤ exp (δ*s)*shield δ z x := by
  unfold shield
  rw [mul_add]
  rw [plane_max,max_le_iff] at q
  exact add_le_add (bump_shift p _ _ _ q.1) (bump_shift p _ _ _ q.2)

theorem shield_upper (p : 0 ≤ δ) (z x : Site N) :
    shield δ z x ≤ 2*exp (δ*(PlaneGrid N).d x z) := by
  have w := shield_shift p z z x le_rfl
  rwa [shield_center,mul_comm] at w

theorem shield_diff (p : 0 ≤ δ) (l : δ ≤ 1) (z x y : Site N) (q : (PlaneGrid N).d y x ≤ 1) :
    |shield δ z y - shield δ z x| ≤ 2*δ*shield δ z x := by
  unfold shield
  rw [add_sub_add_comm,mul_add]
  rw [plane_max,max_le_iff] at q
  exact (abs_add_le _ _).trans (add_le_add
    (bump_diff p l _ _ _ q.1) (bump_diff p l _ _ _ q.2))

theorem shield_lap [NeZero N] (p : 0 ≤ δ) (l : δ ≤ 1) (z x : Site N) :
    lap (shield δ z) (east N) (north N) x ≤ 2*δ^2*shield δ z x := by
  simp only [lap,diff2,shield,east,north,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    add_zero,sub_zero]
  linarith only [bump_lap p l x.1 z.1,bump_lap p l x.2 z.2]

theorem shield_run (p : 0 ≤ δ) (z x y : Site N) {s : ℕ} (q : (PlaneGrid N).d y x ≤ s)
    (l : δ*s ≤ 1) : shield δ z y ≤ 3*shield δ z x := by
  apply (shield_shift p z x y q).trans
  apply mul_le_mul_of_nonneg_right _ (shield_pos ..).le
  apply (exp_le_exp.mpr l).trans
  linarith only [(le_abs_self _).trans (abs_exp_sub_one_le (show |(1:ℝ)| ≤ 1 by norm_num)),
    show |(1:ℝ)| = 1 by norm_num]

end KSVacuum.Uneven.Slab.Elliptic
