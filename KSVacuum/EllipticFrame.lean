import KSVacuum.EllipticShield
import KSVacuum.EllipticSlope

/-!
# The two forward differences on a periodic plane
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
variable {e f : Site N} {u r : Site N → ℂ} {w : Site N → ℝ}
open Hessian

def Frame (e f : Site N) := (e = east N ∧ f = north N) ∨ (e = north N ∧ f = east N)

omit [NeZero N] in
theorem Frame.swap (p : Frame e f) : Frame f e := by
  unfold Frame at *
  tauto

theorem Frame.step (p : Frame e f) (x : Site N) : (PlaneGrid N).d (x+e) x ≤ 1 := by
  rw [Grid.flip,Grid.d]
  norm_cast
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show x+east N = (x.1+1,x.2) by ext <;> simp [east]]
    exact max_le (one_step _) (by rw [Grid.self]; decide)
  rw [show x+north N = (x.1,x.2+1) by ext <;> simp [north]]
  exact max_le (by rw [Grid.self]; decide) (one_step _)

theorem Frame.travel (p : Frame e f) (x : Site N) (s : ℕ) :
    (PlaneGrid N).d (x+s•e) x ≤ s := by
  induction s with
  | zero => simp [Grid.zero]
  | succ s ih =>
    rw [succ_nsmul,← add_assoc,Nat.cast_succ,add_comm (s:ℝ)]
    exact ((PlaneGrid N).tri _ (x+s•e) _).trans (add_le_add (p.step _) ih)

theorem Frame.barrier (p : Frame e f) (hd : 0 ≤ δ) (l : δ ≤ 1) (z : Site N) :
    Barrier e f δ (shield δ z) := by
  refine ⟨shield_pos _ _,?_,fun x => shield_diff hd l z x (x+e) (p.step x),?_,?_⟩
  · intro x
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact shield_lap hd l z x
    rw [lap_swap]
    exact shield_lap hd l z x
  · intro x
    have a := p.step (x-e)
    rw [sub_add_cancel,Grid.flip] at a
    exact shield_diff hd l z _ _ a
  · intro x s q
    exact shield_run hd z x _ (p.travel x s) q

theorem Frame.equation (p : Frame e f) (ha : 0 < a) (k : ℕ) (v : Nodes N) :
    Equation e f a k (massiveInv k N a v) v := by
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact solved ha k v
  exact (solved ha k v).swap

theorem Frame.slope (p : Frame e f) (ha : 0 < a) (hk : 0 < k)
    (hd : 0 ≤ δ) (l : 32*δ ≤ 1) (sm : 32*(k:ℝ)*δ ≤ a)
    (z : Site N) (v : Nodes N) (hp : 0 ≤ H) (hr : ∀ y, ‖v y‖ ≤ H * shield δ z y) :
    let u := massiveInv k N a v
    (k:ℝ)*‖u (z+e) - u z‖ ≤ 64*H/a := by
  have kp : 0 < (k:ℝ) := by positivity
  have d := p.barrier hd (by linarith : δ ≤ 1) z
  have r := p.equation ha k v
  dsimp only
  rcases le_total a (k:ℝ) with v|v
  · let n := ⌈(k:ℝ)/a⌉₊
    have sn : (n:ℝ) ≤ 2*(k:ℝ)/a := by
      apply (Nat.ceil_lt_add_one (show 0 ≤ (k:ℝ)/a by positivity)).le.trans
      field_simp
      linarith
    have m : δ*n ≤ 1/16 := by
      apply (mul_le_mul_of_nonneg_left sn hd).trans
      field_simp
      linarith
    have j : (k:ℝ) ≤ n*a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
    have o := Elliptic.slope r ha d hp hr hk hd m j z
    rw [shield_center] at o
    apply (mul_le_mul_of_nonneg_left o kp.le).trans
    field_simp
    rw [le_div_iff₀ ha] at sn
    linarith only [mul_le_mul_of_nonneg_left sn hp]
  have j : 4*(k:ℝ)^2*δ^2 ≤ a^2 := by
    have z : 2*(k:ℝ)*δ ≤ a := by linarith [mul_nonneg kp.le hd]
    nlinarith only [pow_le_pow_left₀ (by positivity) z 2]
  have o := large_slope r ha d hp hr (by linarith) j z
  rw [shield_center] at o
  apply (mul_le_mul_of_nonneg_left o kp.le).trans
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right v hp,mul_nonneg ha.le hp]

end KSVacuum.Uneven.Slab.Elliptic
