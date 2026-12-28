import KSVacuum.NeumannLaw

/-!
# Linear tilts preserve curvature and yield sub-Gaussian tails about the coordinate mean
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

open Cube.Matrix
variable {P : Potential I} {B : Box I} {c r : ℝ}

def Potential.linear (P : Potential I) (i : I) (a m : ℝ) : Potential I where
  U := P.U - a • (coord i - m • 1)
  A j := P.A j - a • ((if j = i then 1 else 0) : Fn I)
  H := P.H
  dU j := by
    have d := (slope_coord i j).sub ((Slope.one j).smul m)
    simpa using (P.dU j).sub (d.smul a)
  dA j k := by
    have h : Slope j (a • ((if k = i then 1 else 0) : Fn I)) 0 := by
      apply Slope.independent
      intro x t
      split <;> rfl
    simpa using (P.dA j k).sub h

theorem tilted_law (B : Box I) (P : Potential I) (hr : 0 < r) (i : I) (m t : ℝ) :
    (B.law (r⁻¹ • P.U)).tilted (fun x => t * (x i - m)) =
      B.law (r⁻¹ • (P.linear i (r*t) m).U) := by
  have e := B.tilt (r⁻¹ • P.U) (coord i - m • 1) t
  rw [Potential.linear, smul_sub, smul_smul, inv_mul_cancel_left₀ hr.ne']
  simpa using e

theorem tilted_variance (hr : 0 < r) (hc : 0 < c)
    (h : ∀ x ∈ B.carrier, Lower (P.hess x) c) (i : I) (m t : ℝ) :
    ProbabilityTheory.variance (fun x => x i - m)
      ((B.law (r⁻¹ • P.U)).tilted (fun x => t * (x i - m))) ≤ r/c := by
  rw [tilted_law B P hr]
  let Q := P.linear i (r*t) m
  change ProbabilityTheory.variance (fun x => coord i x - m) (B.law (r⁻¹ • Q.U)) ≤ r/c
  rw [ProbabilityTheory.variance_sub_const (X := coord i)
    (coord i).continuous.aestronglyMeasurable, B.variance_eq]
  exact coordinate_variance (P := Q) hr hc h i

theorem tilt_bound (hr : 0 < r) (hc : 0 < c)
    (h : ∀ x ∈ B.carrier, Lower (P.hess x) c) (i : I) :
    Cube.TiltBound (fun x => x i - B.avg (r⁻¹ • P.U) (coord i))
      (B.law (r⁻¹ • P.U)) (r/c) := by
  let U := r⁻¹ • P.U
  refine ⟨?_, ?_, tilted_variance hr hc h i _⟩
  · have e := B.mean U (coord i)
    change (∫ x, coord i x - B.avg U (coord i) ∂B.law U) = 0
    rw [integral_sub (B.integrable_law U (coord i)) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    exact sub_eq_zero.mpr e
  · intro t
    exact B.integrable_law U ⟨_, by fun_prop⟩

theorem coordinate_tails (hr : 0 < r) (hc : 0 < c)
    (h : ∀ x ∈ B.carrier, Lower (P.hess x) c) (i : I) {v : ℝ} (hv : 0 < v) :
    (B.law (r⁻¹ • P.U)).real {x | v ≤ |x i - B.avg (r⁻¹ • P.U) (coord i)|} ≤
      2 * exp (-(v^2)/(2*(r/c))) :=
  (tilt_bound hr hc h i).tails (div_pos hr hc) hv

end KSVacuum.Neumann
