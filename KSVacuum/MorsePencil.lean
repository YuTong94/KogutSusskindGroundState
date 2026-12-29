import KSVacuum.MorseJacobian
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Entrywise smoothness for general resolvents along the compact paths
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian

open Cube.Matrix Matrix
open scoped MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {H : Mat I} {Q : D → Mat I} {x : D} {u : Set D} {r : ℕ∞}
  {f g : ℝ → ℝ}

theorem inverse_entry_smooth {n : WithTop ℕ∞}
    (h : ∀ i j, ContDiffAt ℝ n (fun z => Q z i j) x)
    (p : (Q x).det ≠ 0) (i j : I) :
    ContDiffAt ℝ n (fun z => (Q z)⁻¹ i j) x := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,adjugate_apply]
  apply ((Atlas.det_smooth h).inv p).mul
  apply Atlas.det_smooth
  intro a b
  by_cases e : a = j
  · subst a
    simpa using (contDiffAt_const (𝕜 := ℝ) (n := n) (x := x)
      (c := (Pi.single i 1 : I → ℝ) b))
  simpa only [Matrix.updateRow_apply,ite_eq_right e] using h a b

theorem pencil_nonsingular (p : H.PosDef) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 1 ≤ a+b) :
    (pencil H a b).det ≠ 0 := by
  have e : pencil H a b * (pencil H a b)⁻¹ = 1 := by
    rw [inverse_eval p ha hb hu,pencil_eval p.isHermitian,mul_eval]
    apply Eq.trans _ (one_eval p.isHermitian)
    apply agree
    intro i
    have hp := p.eigenvalues_pos i
    exact mul_inv_cancel₀ ((margin_pos hp).trans_le (denominator hp ha hb hu)).ne'
  have n := congrArg Matrix.det e
  rw [det_mul,det_one] at n
  exact left_ne_zero_of_mul_eq_one n

end KSVacuum.Hessian
