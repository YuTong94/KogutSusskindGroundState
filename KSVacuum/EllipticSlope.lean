import KSVacuum.EllipticCoupling

/-!
# The first lattice difference of a massive inverse gains one power of the mass
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
variable {e f : Site N} {u r : Site N → ℂ} {w : Site N → ℝ}
variable {n : ℕ}

theorem slope (h : Equation e f a k u r) (ha : 0 < a) (b : Barrier e f δ w)
    (hp : 0 ≤ H) (hr : ∀ x, ‖r x‖ ≤ H*w x) (hk : 0 < k)
    (hd : 0 ≤ δ) (l : δ*n ≤ 1/16) (p : (k:ℝ) ≤ n*a) (x : Site N) :
    ‖u (x+e) - u x‖ ≤ (16*H*n/(k:ℝ)^2)*w x := by
  have kp : 0 < (k:ℝ) := by positivity
  have np : 0 < n := by
    by_contra! z
    have : n = 0 := by omega
    simp [this,hk.ne'] at p
  have lo : 4*(k:ℝ)^2*δ^2 ≤ a^2 := by
    have d : 2*(k:ℝ)*δ ≤ a := by
      linarith only [mul_le_mul_of_nonneg_right p hd,mul_le_mul_of_nonneg_right l ha.le,ha]
    exact (show 4*(k:ℝ)^2*δ^2 = (2*k*δ)^2 by ring).le.trans
      (pow_le_pow_left₀ (by positivity) d 2)
  let Z := fun y j => 8*H/(k:ℝ)^2*(w y * arc n j)
  let d := fun y j => ‖increment u e y j‖
  have L (y : Site N) : d y 0 ≤ Z y 0 := by simp [d,Z,arc,increment]
  have R (y : Site N) : d y n ≤ Z y n := by
    have z := b.pos y
    apply (increment_bound b (show 0 ≤ 2*H/a^2 by positivity)
      (uniform_sup h ha b hp lo hr) y n (by linarith)).trans
    have t := pow_le_pow_left₀ kp.le p 2
    unfold Z arc
    field_simp
    linarith only [mul_le_mul_of_nonneg_right t hp]
  have i (y : Site N) (j : ℕ) (v : 0 < j) (q : j < n) :
      (a^2 + 6*(k:ℝ)^2)*(d y j - Z y j) ≤ (k:ℝ)^2*(six e f d y j - six e f Z y j) := by
    rw [mul_sub,mul_sub]
    have z : ‖increment r e y j‖ + (k:ℝ)^2 * six e f Z y j ≤
        (a^2 + 6*(k:ℝ)^2)*Z y j := arc_bound b hd l hp hr hk y j v q
    unfold d
    linarith only [h.coupled y v,z]
  have j := compare_six ha L R i x 1 np
  simp only [d,increment,one_smul] at j
  apply j.trans
  have z := b.pos x
  unfold Z arc
  rw [Nat.cast_one]
  field_simp
  linarith

theorem large_slope (h : Equation e f a k u r) (ha : 0 < a) (b : Barrier e f δ w)
    (hp : 0 ≤ H) (hr : ∀ x, ‖r x‖ ≤ H*w x)
    (l : δ ≤ 1) (p : 4*(k:ℝ)^2*δ^2 ≤ a^2) (x : Site N) :
    ‖u (x+e) - u x‖ ≤ 8*H/a^2*w x := by
  have t := increment_bound b (show 0 ≤ 2*H/a^2 by positivity)
    (uniform_sup h ha b hp p hr) x 1 (by simpa using l)
  simp only [increment,one_smul] at t
  exact t.trans_eq (by ring)

end KSVacuum.Uneven.Slab.Elliptic
