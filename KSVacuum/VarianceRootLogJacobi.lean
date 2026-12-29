import KSVacuum.VarianceRootBlend

/-!
# Rooted logarithms by compact integration of the Jacobian correction
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Matrix
open scoped MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {x : I → ℝ} {k n : ℕ}
  {G : Hessian.Grid I} {Q : (I → ℝ) → Mat I} {P D : Mat I}
  {F Y : (I → ℝ) → I → ℝ} {α β B C V c M L R t : ℝ}

/-- For `K = P⁻¹ (D-P)`, the integrand is `(1+tK)⁻¹ K`. -/
def traceCurve (P D : Mat I) (t : ℝ) := (blend P D t)⁻¹ * (D-P)

def logCorrection (P D : Mat I) := Hessian.integral (traceCurve P D)

omit [Fintype I] [DecidableEq I] in
theorem segment_derivative (P D : Mat I) (t : ℝ) (i j : I) :
    HasDerivAt (fun u => blend P D (t+u) i j) ((D-P) i j) 0 := by
  simp only [blend,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
  have e := (hasDerivAt_id' (0:ℝ)).const_add t
  convert (((e.const_sub 1).mul_const (P i j)).add (e.mul_const (D i j))) using 1
  ring

theorem segment_log_derivative (d : (blend P D t).det ≠ 0) :
    HasDerivAt (fun u => log |(blend P D u).det|) (traceCurve P D t).trace t := by
  have l := log_determinant (Z := fun r => blend P D (t+r)) (D := D-P)
    (by simpa using d) (segment_derivative P D t)
  have w : HasDerivAt (fun u => log |(blend P D (t+u)).det|) (traceCurve P D t).trace (t-t) := by
    simpa only [traceCurve,sub_self,add_zero] using l
  have y (r : ℝ) : t + (r-t) = r := by ring
  simpa only [y] using w.comp_sub_const t t

theorem curve_regular (d : ∀ t ∈ Set.Icc (0:ℝ) 1, (blend P D t).det ≠ 0) :
    Hessian.Regular (traceCurve P D) := by
  intro i j
  rw [Set.uIcc_of_le zero_le_one]
  intro t ht
  have s (k l : I) : ContDiffAt ℝ ∞ (fun u => blend P D u k l) t := by
    simp only [blend,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  simp only [traceCurve,Matrix.mul_apply]
  apply ContinuousAt.continuousWithinAt
  exact (ContDiffAt.sum fun k _ =>
    (inverse_entry_smooth s (d _ ht) i k).mul (contDiffAt_const (c := (D-P) k j))).continuousAt

theorem log_correction (d : ∀ t ∈ Set.Icc (0:ℝ) 1, (blend P D t).det ≠ 0) :
    (logCorrection P D).trace = log |D.det| - log |P.det| := by
  have c := curve_regular d
  have h : ContinuousOn (fun t => (traceCurve P D t).trace) (Set.uIcc 0 1) :=
    continuousOn_finsetSum _ (fun i _ => c i i)
  have k (t) (ht : t ∈ Set.uIcc (0:ℝ) 1) :=
    segment_log_derivative (d t (by rwa [Set.uIcc_of_le zero_le_one] at ht))
  have v := intervalIntegral.integral_eq_sub_of_hasDerivAt k
    (h.intervalIntegrable (μ := volume))
  have e : (logCorrection P D).trace = ∫ t in (0:ℝ)..1, (traceCurve P D t).trace :=
    (intervalIntegral.integral_finsetSum (fun i _ => (c i i).intervalIntegrable)).symm
  rw [e,v]
  simp [blend]

theorem sqrt_log (a : P.PosDef) :
    log |(CFC.sqrt P).det| = (1/2 : ℝ)*(cfc log P).trace := by
  have w : ((CFC.sqrt P).det)^2 = P.det := by
    rw [sq,← Matrix.det_mul,CFC.sqrt_mul_sqrt_self _ a.posSemidef.nonneg]
  rw [log_abs,log_trace a,← w,Real.log_pow]
  norm_num
  ring

def diagonalLog (P D : Mat I) (i : I) :=
  (1/2 : ℝ) * (cfc log P) i i + logCorrection (CFC.sqrt P) D i i

theorem diagonal_sum (a : P.PosDef)
    (d : ∀ t ∈ Set.Icc (0:ℝ) 1, (blend (CFC.sqrt P) D t).det ≠ 0) :
    ∑ i, diagonalLog P D i = log |D.det| := by
  unfold diagonalLog
  rw [sum_add_distrib,← mul_sum]
  change (1/2 : ℝ) * (cfc log P).trace + (logCorrection (CFC.sqrt P) D).trace = _
  rw [log_correction d,sqrt_log a]
  ring

end KSVacuum.Perturbed.Variance.Roots
