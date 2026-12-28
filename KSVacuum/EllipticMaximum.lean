import KSVacuum.EllipticEquations

/-!
# Comparison with supersolutions of the massive lattice equation
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
variable {e f : Site N} {u r : Site N → ℂ} {w : Site N → ℝ}

theorem dominated (h : Equation e f a k u r) (ha : 0 < a) (w : Site N → ℝ)
    (sup : ∀ x, ‖r x‖ + (k:ℝ)^2 * near w e f x ≤ (a^2+4*(k:ℝ)^2)*w x)
    (x : Site N) : ‖u x‖ ≤ w x := by
  let b := fun y => ‖u y‖ - w y
  obtain ⟨y,_,hy⟩ := exists_max_image univ b univ_nonempty
  have t (z : Site N) := hy z (mem_univ _)
  have d : near (fun z => ‖u z‖) e f y ≤ near w e f y + 4*b y := by
    unfold near
    have q (z : Site N) : ‖u z‖ ≤ w z + b y := by
      have p : ‖u z‖ - w z ≤ b y := t z
      linarith only [p]
    linarith only [q (y+e),q (y-e),q (y+f),q (y-f)]
  have r' := mul_le_mul_of_nonneg_left d (sq_nonneg (k:ℝ))
  have b0 : a^2*b y ≤ 0 := by
    unfold b at *
    linarith only [r',h.subsolution y,sup y]
  exact sub_nonpos.mp ((t x).trans (nonpos_of_mul_nonpos_right b0 (by positivity)))

structure Barrier (e f : Site N) (δ : ℝ) (w : Site N → ℝ) : Prop where
  pos : ∀ x, 0 < w x
  lap_bound : ∀ x, lap w e f x ≤ 2*δ^2*w x
  edge : ∀ x, |w (x+e) - w x| ≤ 2*δ*w x
  back : ∀ x, |w (x-e) - w x| ≤ 2*δ*w x
  run : ∀ (x : Site N) (s : ℕ), δ*s ≤ 1 → w (x+s•e) ≤ 3*w x

theorem sup_bound (h : Equation e f a k u r) (ha : 0 < a) (b : Barrier e f δ w)
    (hp : 0 ≤ H) (lo : 2*(k:ℝ)^2*δ^2 < a^2) (hr : ∀ x, ‖r x‖ ≤ H*w x)
    (x : Site N) : ‖u x‖ ≤ H/(a^2 - 2*(k:ℝ)^2*δ^2)*w x := by
  let C := H/(a^2 - 2*(k:ℝ)^2*δ^2)
  have l := sub_pos.mpr lo
  have cp : 0 ≤ C := div_nonneg hp l.le
  have ex : C*(a^2 - 2*(k:ℝ)^2*δ^2) = H := div_mul_cancel₀ H l.ne'
  apply dominated h ha (fun x => C*w x) _ x
  intro y
  have t : near (fun x => C*w x) e f y = C*(lap w e f y + 4*w y) := by
    rw [← near_lap]
    unfold near
    ring
  rw [t]
  linarith only [hr y,congrArg (fun t => t*w y) ex,
    mul_le_mul_of_nonneg_left (b.lap_bound y) (mul_nonneg (sq_nonneg (k:ℝ)) cp)]

theorem uniform_sup (h : Equation e f a k u r) (ha : 0 < a) (b : Barrier e f δ w)
    (hp : 0 ≤ H) (lo : 4*(k:ℝ)^2*δ^2 ≤ a^2) (hr : ∀ x, ‖r x‖ ≤ H*w x)
    (x : Site N) : ‖u x‖ ≤ 2*H/a^2*w x := by
  have v : 2*(k:ℝ)^2*δ^2 < a^2 := by nlinarith only [lo,sq_pos_of_pos ha]
  apply (sup_bound h ha b hp v hr x).trans
  apply mul_le_mul_of_nonneg_right _ (b.pos x).le
  rw [div_le_div_iff₀ (sub_pos.mpr v) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left lo hp]

end KSVacuum.Uneven.Slab.Elliptic
