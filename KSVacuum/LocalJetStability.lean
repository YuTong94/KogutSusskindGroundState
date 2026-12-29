import KSVacuum.LocalJetJacobian

/-!
# Stability in the maximum norm for matrices without symmetry
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian.Coordinates

open Perturbed.Variance
variable {I : Type} [Fintype I] {x : I → ℝ} {n r s : ℕ}
  {f g : (I → ℝ) → ℝ} {B C A V α β : ℝ} {w : I → ℝ}
  {G : Grid I}
open Matrix Cube.Matrix
variable {P D : Mat I} {L M c : ℝ} (p : 0 < α) (m : 0 ≤ M)
  (q : G.Bound α M P) (b : 0 ≤ B) (a : ∀ y, ‖y‖ ≤ B * ‖P *ᵥ y‖)

def radWeight (G : Grid I) (β : ℝ) (i : I) (j : I) := β * G.d i j

def perturb (P : Mat I) (w : I → ℝ) : Mat I :=
  Matrix.of fun i j => (exp (w i - w j) - 1) * P i j

include p m q in
theorem perturb_row (hc : 0 < c) (i : I) (y : I → ℝ) :
    ‖perturb P (radWeight G (decay α c M) i) *ᵥ y‖ ≤ c/2 * ‖y‖ := by
  let d := decay α c M
  have t := decay_range p hc m
  have l : 0 < α-d := by unfold d; linarith [t.2]
  have v (j k : I) :
      |radWeight G d i j - radWeight G d i k| ≤ d*G.d j k := by
    rw [radWeight,radWeight,← mul_sub,abs_mul,abs_of_pos t.1]
    exact mul_le_mul_of_nonneg_left (G.lip i j k) t.1.le
  have e : Schur (fun i j => exp ((d+(α-d))*G.d i j)*P i j) M := by
    rw [show d+(α-d) = α by ring]
    exact q.schur
  have z := weighted_schur t.1.le l v e
  apply row_norm _ (half_pos hc).le
  exact fun j => (z.row j).trans (decay_small p hc m)

def lowerRate (B : ℝ) := 1/(1+B)

include b in
theorem lowerRate_bounds : 0 < lowerRate B ∧ B*lowerRate B ≤ 1 := by
  rw [lowerRate,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 1+B)]
  exact ⟨by positivity,by linarith⟩

include b a in
theorem stable (v : ∀ y, ‖D *ᵥ y‖ ≤ lowerRate B / 2 * ‖y‖) (y : I → ℝ) :
    ‖y‖ ≤ 2*B * ‖(P+D) *ᵥ y‖ := by
  have r : ‖P *ᵥ y‖ ≤ ‖(P+D) *ᵥ y‖ + ‖D *ᵥ y‖ := by
    simpa only [add_mulVec,add_sub_cancel_right] using norm_sub_le ((P+D) *ᵥ y) (D *ᵥ y)
  linarith only [a y,mul_le_mul_of_nonneg_left r b,mul_le_mul_of_nonneg_left (v y) b,
    mul_le_mul_of_nonneg_right (lowerRate_bounds b).2 (norm_nonneg y)]

end KSVacuum.Hessian.Coordinates
