import KSVacuum.RegularActionLocal
import KSVacuum.RegularActionComparison

/-!
# Exponential profile for squared errors in the frame comparison
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction

open Atlas Finset Real
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {N M T : ℕ} (U : Edge N M T → GroupQ)
  (v y b : Energy.Lattice) (e : Index) (i a : Fin 3)
variable {r R : ℕ} {δ C : ℝ}
variable {k : ℕ} {g f : Uneven.AxisMap k} {c γ J K : ℝ} {D : Responses g f c}

def angleCost (γ : ℝ) :=
  (72*errorCost)^2 * ((8 : ℕ).factorial / (γ/2)^8 : ℝ) * exp (γ*8)

theorem angleCost_nonneg (γ : ℝ) : 0 ≤ angleCost γ := by
  unfold angleCost
  positivity

theorem scale_sq (p : 0 < γ) {R d : ℝ} (w : 0 ≤ R) (h : R ≤ d + 8) :
    (72*errorCost)^2 * R^8 * exp (γ/2*R) ≤ angleCost γ * exp (γ*d) := by
  have q := polynomial_exp (half_pos p) 8 w
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q
    (sq_nonneg (72*errorCost))) (exp_pos _).le).trans ?_
  rw [angleCost,← mul_assoc ((72*errorCost)^2) _ (exp _),mul_assoc _ (exp _) (exp _),
    mul_assoc _ (exp (γ*8)) (exp _),← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h p.le]

variable [NeZero N] [NeZero M] [NeZero T]

def reserve (γ δ : ℝ) := angleCost γ * δ^2 * envelope U (project N M T v) (γ/2)

omit [NeZero N] [NeZero M] [NeZero T] in
theorem reserve_nonneg (γ δ : ℝ) : 0 ≤ reserve U v γ δ :=
  mul_nonneg (mul_nonneg (angleCost_nonneg _) (sq_nonneg _)) (envelope_nonneg ..)

theorem error_square (p : 0 < γ) (q : Curvature U δ) (m : InBox (displace v y) 7) :
    ‖discrepancy U v y a e‖^2 ≤ reserve U v γ δ * exp (γ*rootDist y e) := by
  let x := project N M T v
  let r := extent y e
  let s := localSize U x δ r
  have l : 0 ≤ s := localSize_nonneg U x q.nonneg
  have b := discrepancy_at U v y e a m l (localSize_bound U x q)
  refine (pow_le_pow_left₀ (norm_nonneg _) b 2).trans ?_
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
  have u := localSize_quartic U x (half_pos p) q.nonneg r
  refine (mul_le_mul_of_nonneg_left u (by positivity)).trans ?_
  let E := envelope U x (γ/2)
  have t : 0 ≤ E := envelope_nonneg U x
  have a := scale_sq p (Nat.cast_nonneg _) (extent_le y e)
  calc
    _ = ((72*errorCost)^2 * (r:ℝ)^8 * exp (γ/2*r)) * (δ^2*E) := by
      dsimp only [r,E,x]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ δ^2*E)).trans_eq
      (by unfold reserve; dsimp only [E,x]; ring)

end KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction
