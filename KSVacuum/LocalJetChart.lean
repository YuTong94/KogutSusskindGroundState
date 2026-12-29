import KSVacuum.LocalJetInverseEntries

/-!
# A smooth change of variables with spatial estimates and a uniform lower Lipschitz bound
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}
variable {i j : I} (p : 0 < α) {F : (I → ℝ) → I → ℝ}
  (geo : G.Growth V s) (hV : 0 ≤ V)
open Matrix
variable {R L : ℝ}

structure ChartTest (G : Grid I) (α B L R V : ℝ) (s n : ℕ)
    (F : (I → ℝ) → I → ℝ) : Prop where
  rate : 0 < α
  cost : 0 ≤ B
  slope : 0 ≤ L
  radius : 0 ≤ R
  geometry : G.Growth V s
  volume : 0 ≤ V
  lower : ∀ y ∈ closedBall 0 R, ∀ z ∈ closedBall 0 R, ‖y-z‖ ≤ L * ‖F y-F z‖
  forward : ∀ y ∈ ball 0 R, VectorTest G α (n+1) B y F

def jacRate (V α B L : ℝ) (s : ℕ) :=
  decay (α/2/2) (lowerRate L) (B * price V (α/2) s)

def jacCost (V α B L : ℝ) (s n : ℕ) :=
  invCost V (jacRate V α B L s) B (2*L) s n

def jacInvRate (V α B L : ℝ) (s n : ℕ) := invRate (jacRate V α B L s) n

namespace ChartTest
variable (h : ChartTest G α B L R V s n F) (a : x ∈ ball 0 R)
include h

theorem jac_rate : 0 < jacRate V α B L s ∧ jacRate V α B L s ≤ α/2 := by
  have k := half_pos h.rate
  have u := decay_range (half_pos k) (lowerRate_bounds h.slope).1
    (mul_nonneg h.cost (price_nonneg h.volume k s))
  exact ⟨u.1,u.2.trans (by linarith)⟩

theorem inverse_rate :
    0 < jacInvRate V α B L s n ∧ jacInvRate V α B L s n ≤ α/2 :=
  let v := inv_rate h.jac_rate.1 n
  ⟨v.1,v.2.trans h.jac_rate.2⟩

theorem inverse_cost : 0 ≤ jacCost V α B L s n :=
  (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.slope).trans (inv_cost ..)

theorem injective : Set.InjOn F (closedBall 0 R) := by
  intro y hy z hz e
  have d := h.lower _ hy _ hz
  rw [e,sub_self,norm_zero,mul_zero] at d
  exact sub_eq_zero.mp (norm_le_zero_iff.mp d)

include a
variable [DecidableEq I]

theorem nonsingular : (jacD F x).det ≠ 0 := by
  rw [jacD_det]
  exact (jacobian_value (closedBall_mem_nhds_of_mem a) h.injective h.lower
    (h.forward x a).smooth (by simp)).2

theorem lower_differential (y : I → ℝ) : ‖y‖ ≤ L * ‖jacD F x *ᵥ y‖ := by
  rw [← linear_apply,jacD_linear]
  exact derivative_lower (closedBall_mem_nhds_of_mem a) h.lower
    ((h.forward x a).smooth.differentiableAt (by simp)).hasFDerivAt y

theorem inverse_entries (i j : I) :
    |(jacD F x)⁻¹ i j| ≤ 2*L * attenuate G (jacRate V α B L s) i j := by
  have e := half_pos h.rate
  have t := (h.forward x a).jacobian
  have g := h.geometry.bound (H := jacD F x) h.volume e h.cost (fun i j => (t i j).value)
  exact nonsymmetric_inverse (half_pos e) (mul_nonneg h.cost (price_nonneg h.volume e s)) g
    h.slope (h.lower_differential a) (h.nonsingular a) i j

theorem inverse_matrix :
    MatrixTest G (jacInvRate V α B L s n) n (jacCost V α B L s n) x (fun y => (jacD F y)⁻¹) :=
  ((h.forward x a).jacobian.weaken h.cost h.jac_rate.2 le_rfl le_rfl).inverse h.jac_rate.1
    h.geometry h.volume h.cost (mul_nonneg (by norm_num) h.slope) (h.nonsingular a)
    (h.inverse_entries a)

end ChartTest

end KSVacuum.Hessian.Coordinates
