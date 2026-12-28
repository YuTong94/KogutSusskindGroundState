import KSVacuum.EllipticParabola

/-!
# Comparison on the product of the spatial torus with a finite separation interval
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
variable {e f : Site N} {u r : Site N → ℂ} {w : Site N → ℝ}
variable {n : ℕ} {b d : Site N → ℕ → ℝ}

omit [NeZero N] in
theorem six_bound (x : Site N) {s : ℕ} (p : s < n) (C : ℝ)
    (h : ∀ y j, j ≤ n → d y j ≤ b y j + C) :
    six e f d x s ≤ six e f b x s + 6*C := by
  unfold six
  linarith only [h x (s+1) p,h x (s-1) (by omega),h (x+e) (s-1) (by omega),
    h (x-e) (s+1) p,h (x+f) s p.le,h (x-f) s p.le]

theorem compare_six (ha : 0 < a) (l : ∀ x, d x 0 ≤ b x 0)
    (r : ∀ x, d x n ≤ b x n)
    (h : ∀ x j, 0 < j → j < n →
      (a^2 + 6*(k:ℝ)^2)*(d x j - b x j) ≤ (k:ℝ)^2*(six e f d x j - six e f b x j))
    (x : Site N) (j : ℕ) (q : j ≤ n) : d x j ≤ b x j := by
  let S : Finset (Site N × ℕ) := univ ×ˢ Iic n
  let v := fun z : Site N × ℕ => d z.1 z.2 - b z.1 z.2
  have m (y : Site N) (s : ℕ) (p : s ≤ n) : (y,s) ∈ S := by simp [S,p]
  obtain ⟨⟨y,s⟩,hy,hm⟩ := exists_max_image S v ⟨_,m x j q⟩
  have p : s ≤ n := by simpa [S] using hy
  apply sub_nonpos.mp
  apply le_trans (hm _ (m x j q))
  change d y s - b y s ≤ 0
  by_cases ps : s = 0
  · subst s
    exact sub_nonpos.mpr (l y)
  rcases p.eq_or_lt with rfl|u
  · exact sub_nonpos.mpr (r y)
  have a' := six_bound (e := e) (f := f) (b := b) (d := d) y u (d y s - b y s)
    (fun z i hi => by
      have t : d z i - b z i ≤ d y s - b y s := hm _ (m z i hi)
      linarith only [t])
  have c := mul_le_mul_of_nonneg_left a' (sq_nonneg (k:ℝ))
  apply nonpos_of_mul_nonpos_right _ (sq_pos_of_pos ha)
  linarith only [c,h y s (by omega) u]

omit [NeZero N] in
theorem increment_bound (b : Barrier e f δ w) (hp : 0 ≤ H) (hr : ∀ y, ‖r y‖ ≤ H*w y)
    (x : Site N) (s : ℕ) (p : δ*s ≤ 1) : ‖increment r e x s‖ ≤ 4*H*w x := by
  apply (norm_sub_le _ _).trans
  linarith only [hr (x+s•e),hr x,mul_le_mul_of_nonneg_left (b.run x s p) hp]

omit [NeZero N] in
theorem arc_bound (b : Barrier e f δ w) (hd : 0 ≤ δ) (l : δ*n ≤ 1/16)
    (hp : 0 ≤ H) (hr : ∀ y, ‖r y‖ ≤ H*w y) (hk : 0 < k)
    (x : Site N) (j : ℕ) (p : 0 < j) (q : j < n) :
    let Z := fun y s => 8*H/(k:ℝ)^2 * (w y * arc n s)
    ‖increment r e x j‖ + (k:ℝ)^2*six e f Z x j ≤ (a^2 + 6*(k:ℝ)^2)*Z x j := by
  let C := 8*H/(k:ℝ)^2
  have cp : 0 ≤ C := by unfold C; positivity
  have cc : (k:ℝ)^2*C = 8*H := mul_div_cancel₀ _ (by positivity)
  have lp : δ*j ≤ 1 := by
    have d : (j:ℝ) ≤ n := by exact_mod_cast q.le
    linarith only [mul_le_mul_of_nonneg_left d hd,l]
  have t := b.curve hd l x p q
  have h := mul_le_mul_of_nonneg_left t (mul_nonneg (sq_nonneg (k:ℝ)) cp)
  have z := b.pos x
  have R := mul_nonneg (sq_nonneg a) (mul_nonneg cp (mul_nonneg z.le (arc_nonneg q.le)))
  dsimp only
  change ‖increment r e x j‖ + (k:ℝ)^2*six e f (fun y s => C*(w y * arc n s)) x j ≤
    (a^2 + 6*(k:ℝ)^2)*(C*(w x*arc n j))
  have v : six e f (fun y s => C*(w y * arc n s)) x j =
      C * six e f (fun y s => w y * arc n s) x j := by unfold six; ring
  rw [v]
  linarith only [h,R,congrArg (fun r => r*w x) cc,increment_bound b hp hr x j lp,
    mul_nonneg hp z.le]

end KSVacuum.Uneven.Slab.Elliptic
