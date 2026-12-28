import KSVacuum.TreeProjection

/-!
# Exact kinetic metric at the origin in an arbitrary local frame
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
open Haar Hodge Initialization Oscillator.Colour

variable {N m : ℕ} (hn : 0 < N) (g : Gauge N)

variable (hm : 1 < m)

set_option maxHeartbeats 100000

def along (L : Residual N →L[ℝ] ℂ) :=
  ∑ i, ‖L (Well.line hn hm i)‖^2

theorem real_frame (L : StrongDual ℝ (Residual N)) :
    (∑ i, L (raw hn g (axis i))^2) = ∑ j, L (Well.line hn hm j)^2 := by
  let B := (coordinates hn).toContinuousLinearEquiv.toContinuousLinearMap
  let P := (project hn g).toContinuousLinearMap
  let W := L.comp B
  have t (a : Tangent N) : W (P a) = L (raw hn g a) := congrArg L (lift_project hn g a)
  have e : ‖W.comp P‖ = ‖W‖ := by
    apply le_antisymm
    · apply (W.comp P).opNorm_le_bound (norm_nonneg W)
      intro a
      exact (W.le_opNorm (P a)).trans (mul_le_mul_of_nonneg_left
        (project_le hn g a) (norm_nonneg W))
    apply W.opNorm_le_bound (norm_nonneg (W.comp P))
    intro v
    obtain ⟨a,d,k⟩ := project_onto hn g v
    have q := (W.comp P).le_opNorm a
    change ‖W (project hn g a)‖ ≤ _ at q
    rwa [d,k] at q
  have q := congrArg (fun z : ℝ => z ^ 2) e
  change ‖W.comp P‖^2 = ‖W‖^2 at q
  rw [OrthonormalBasis.norm_dual (EuclideanSpace.basisFun (Generator N) ℝ) (W.comp P),
    OrthonormalBasis.norm_dual (Oscillator.basis hn (Plan.manuscript m hm N).2 1) W] at q
  simp only [EuclideanSpace.basisFun_apply] at q
  change (∑ i, W (P (axis i))^2) = ∑ j, L (Well.line hn hm j)^2 at q
  simp_rw [t] at q
  exact q

theorem tight_frame (L : Residual N →L[ℝ] ℂ) :
    (∑ i, ‖L (raw hn g (axis i))‖^2) = along hn hm L := by
  let A := Complex.reCLM.comp L
  let B := Complex.imCLM.comp L
  have e (y : Residual N) : ‖L y‖^2 = (A y)^2 + (B y)^2 :=
    sub_eq_iff_eq_add'.mp (Complex.sq_norm_sub_sq_re _)
  simp only [along,e,sum_add_distrib,real_frame hn g hm]

theorem real_along (L : StrongDual ℝ (Residual N)) (v : Residual N) :
    L v ^ 2 ≤ (∑ j, L (Well.line hn hm j)^2) * ‖v‖^2 := by
  let B := (coordinates hn).toContinuousLinearEquiv.toContinuousLinearMap
  let W := L.comp B
  have t := W.le_opNorm ((coordinates hn).symm v)
  change ‖L (coordinates hn ((coordinates hn).symm v))‖ ≤ _ at t
  rw [LinearEquiv.apply_symm_apply] at t
  have q := pow_le_pow_left₀ (norm_nonneg _) (t.trans (mul_le_mul_of_nonneg_left
    (Atlas.inverse_small hn v) (norm_nonneg W))) 2
  rw [Real.norm_eq_abs,sq_abs,mul_pow,OrthonormalBasis.norm_dual (Oscillator.basis hn
    (Plan.manuscript m hm N).2 1) W] at q
  exact q

theorem along_bound (L : Residual N →L[ℝ] ℂ) (v : Residual N) :
    ‖L v‖^2 ≤ along hn hm L * ‖v‖^2 := by
  let A := Complex.reCLM.comp L
  let B := Complex.imCLM.comp L
  have e (y : Residual N) : ‖L y‖^2 = (A y)^2 + (B y)^2 :=
    sub_eq_iff_eq_add'.mp (Complex.sq_norm_sub_sq_re _)
  simp only [along,e,sum_add_distrib,add_mul]
  exact add_le_add (real_along hn hm A v) (real_along hn hm B v)

end KSVacuum.Physical.Slice
