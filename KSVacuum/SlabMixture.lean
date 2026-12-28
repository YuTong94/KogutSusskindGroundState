import KSVacuum.SlabShifted

/-!
# Summing perturbations of the local massive inverses
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {u : Weight E} {v : Weight F} {D : E →ₗ[ℂ] F} {ε : ℝ}
variable {a H : ℝ}
open Filter

theorem sum_pair_limit {z : ℕ → ℂ} {x y : ℕ → ℝ} {b : ℂ} {X Y r : ℝ}
    (hz : HasSum z b) (hx : HasSum (fun i => x i ^ 2) (X^2))
    (hy : HasSum (fun i => y i ^ 2) (Y^2)) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hr : 0 ≤ r) (e : ∀ i, ‖z i‖ ≤ r * x i * y i) : ‖b‖ ≤ r * X * Y := by
  have h := (tendsto_const_nhds (x := r) (f := atTop (α := ℕ))).mul
    (hx.tendsto_sum_nat.sqrt.mul hy.tendsto_sum_nat.sqrt)
  rw [sqrt_sq hX,sqrt_sq hY,← mul_assoc] at h
  refine le_of_tendsto_of_tendsto' hz.tendsto_sum_nat.norm h fun n => ?_
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun i _ => e i)).trans
  simp_rw [mul_assoc r, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hr
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  exact (range n).sum_mul_sq_le_sq_mul_sq x y

/-- The weighted norms of all partial sums are controlled by the original
square-root multiplier J. No sum of norms of the resolvents is needed. -/
structure Mixture (D : E →ₗ[ℂ] F) (J : E →ₗ[ℂ] E) (H : ℝ) where
  m : ℕ → ℝ
  b : ℕ → ℝ
  R : ℕ → E →ₗ[ℂ] E
  gap : ∀ n, 1 ≤ H*m n
  pos : ∀ n, 0 ≤ b n
  inverse : ∀ n, Solves D (m n) (R n)
  series : ∀ x y, HasSum (fun n => (b n:ℂ) * ⟪x,R n y⟫_ℂ) ⟪J x,J y⟫_ℂ

namespace Mixture
variable {J : E →ₗ[ℂ] E} (d : Mixture D J H)

def part (x : E) (n : ℕ) := √(d.b n) * massNorm D (d.m n) (d.R n x)

theorem squares (x : E) : HasSum (fun n => d.part x n ^ 2) (‖J x‖^2) := by
  apply Complex.hasSum_ofReal.mp
  have s := d.series x x
  rw [inner_self_eq_norm_sq_to_K] at s
  push_cast
  refine s.congr_fun fun i => ?_
  rw [← Complex.ofReal_pow, part, mul_pow, sq_sqrt (d.pos i), ← (d.inverse i).swap, massive_self]
  push_cast
  rfl

include d in
theorem conjugate_bound (h : Both u v D ε) (he : 0 ≤ ε)
    (hH : 0 ≤ H) (hs : 6*(ε*H) ≤ 1) (x y : E) :
    ‖⟪J (u.up x),J (u.down y)⟫_ℂ - ⟪J x,J y⟫_ℂ‖ ≤ 6*(ε*H)*‖J x‖*‖J y‖ := by
  apply sum_pair_limit ((d.series _ _).sub (d.series x y)) (d.squares x)
    (d.squares y) (norm_nonneg _) (norm_nonneg _) (by positivity)
  intro i
  simp only [← mul_sub, norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (d.pos i),u.move]
  apply (mul_le_mul_of_nonneg_left
    (resolvent_change h he hH (d.gap i) hs (d.inverse i) x y) (d.pos i)).trans_eq
  unfold part
  linear_combination -6*(ε*H)*massNorm D (d.m i) (d.R i x)*massNorm D (d.m i) (d.R i y) *
    (sq_sqrt (d.pos i))

end Mixture

end KSVacuum.Uneven.Slab
