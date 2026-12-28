import KSVacuum.EllipticFirstPair

/-!
# Weighted square to pointwise estimates for the two lowest poles
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
variable {k N : ℕ} [NeZero N] {a H δ : ℝ}
variable {e f : Site N} {u r : Site N → ℂ} {w : Site N → ℝ}
variable {R α : ℝ} {z : Site N} {v : Nodes N}
variable {c p B : ℝ}
variable {A D : Nodes N →ₗ[ℂ] Nodes N} {C L : ℝ}
variable {s : ℕ → ℝ} {t : ℝ}

def Pointwise (v : Nodes N) (k : ℕ) (α H : ℝ) (y : Site N) :=
  ∀ z, exp (profile k α y z) * ‖v z‖ ≤ H

omit [NeZero N] in
theorem weight_shift (p : 0 ≤ α) (k : ℕ) (y z x : Site N) :
    exp (profile k α y z) ≤ exp (profile k α z x) * exp (profile k α y x) := by
  rw [← exp_add,exp_le_exp]
  exact sub_le_iff_le_add.mp (le_trans (le_abs_self _) (profile_bound (k := k) y z x p))

theorem Rows.pointwise {y : Site N} (h : Rows k α C A) (p : 0 ≤ α)
    (g : Pointwise v k α H y) (hp : 0 ≤ H) : Pointwise (A v) k α (C*H) y := by
  intro z
  rw [action]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (exp_pos _).le).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (h z) hp)
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_right (weight_shift p k y z x) (by positivity)).trans
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (g x) (by positivity))

def Smoothing (k : ℕ) (α C : ℝ) (A : Nodes N →ₗ[ℂ] Nodes N) :=
  ∀ (y : Site N) (v : Nodes N), Pointwise (A v) k α
    (C/k * ‖scaleMap (profile k α y) v‖) y

theorem weighted_row_sq (h : Rows k (2*α) C A)
    (l : ∀ z x, ‖entry A z x‖ ≤ L^2) (z : Site N) :
    ∑ x, (exp (profile k α z x) * ‖entry A z x‖)^2 ≤ L^2 * C := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (h z) (sq_nonneg L))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have t : profile k (2*α) z x = profile k α z x + profile k α z x :=
    by unfold profile; ring
  rw [t,exp_add]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (l z x) (by positivity))

theorem scaled_norm (y : Site N) (v : Nodes N) (α : ℝ) (k : ℕ) :
    ∑ x, (exp (profile k α y x)*‖v x‖)^2 = ‖scaleMap (profile k α y) v‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun x _ => ?_
  change _ = ‖(exp (profile k α y x):ℂ) * v x‖^2
  rw [norm_mul,Complex.norm_real,norm_of_nonneg (exp_pos _).le]

theorem smoothing_of_entries (p : 0 ≤ α) (h : Rows k (2*α) C A) (q : 0 ≤ C)
    (u : 0 ≤ L) (l : ∀ z x, ‖entry A z x‖ ≤ (L/k)^2) :
    Smoothing k α (L * √C) A := by
  intro y v z
  let f := fun x => exp (profile k α z x) * ‖entry A z x‖
  let g := fun x => exp (profile k α y x) * ‖v x‖
  rw [action]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (exp_pos _).le).trans ?_
  apply le_trans (b := ∑ x, f x * g x)
  · rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (weight_shift p k y z x) (by positivity)).trans_eq
      (by dsimp [f,g]; ring)
  apply le_of_sq_le_sq _ (by positivity)
  apply (univ.sum_mul_sq_le_sq_mul_sq f g).trans
  dsimp only [f,g]
  rw [scaled_norm]
  apply (mul_le_mul_of_nonneg_right (weighted_row_sq h l z) (sq_nonneg _)).trans
  rw [mul_pow,div_pow,div_pow,mul_pow,Real.sq_sqrt q]
  exact le_of_eq (by ring)

def pairCost (B : ℝ) := entryCost B * √(productCost B)

theorem pairCost_pos (B : ℝ) : 0 < pairCost B :=
  mul_pos (entryCost_pos B) (sqrt_pos.2 (productCost_pos B))

theorem pair_smoothing (hk : 0 < k) (q : k ≤ N) (r : Rate B α) (h : Poles B s)
    (l : Capped B s) : Smoothing k α (pairCost B) (radial k N (pair s)) :=
  smoothing_of_entries r.pos.le (pair_rows hk r h) (productCost_pos B).le
    (entryCost_pos B).le (pair_bound hk q h l)

end KSVacuum.Uneven.Slab.Elliptic
