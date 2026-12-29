import KSVacuum.MicroEulerEndpointDerivative

/-!
# Differentiating speed squared and the magnetic supporting term
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset

variable {A B C : RealField N M} {p w v : RealPath N M} {z : SpeedField N M}
  {m r : ℝ}

variable {U : ℝ → RealField N M} {t : ℝ} (d : HasDerivAt U C t)
include d

theorem twice_mass_deriv :
    HasDerivAt (fun x => 2*mass (U x)) (momentum (U t) C) t := by
  unfold mass momentum
  simp only [mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  have y := hasDerivAt_pi.mp d i
  have g := (y.inner ℝ y).const_mul 2
  simp only [real_inner_self_eq_norm_sq] at g
  exact g.congr_deriv (by rw [real_inner_comm (U t i) (C i)]; ring)

omit [NeZero N] [NeZero M] in
theorem sphere_orthogonal (h : ∀ x i, ‖U x i‖ = 1) (i : SpatialEdge N M) :
    ⟪U t i,C i⟫ = 0 := by
  have y := hasDerivAt_pi.mp d i
  have g := y.inner ℝ y
  have a : (fun x => ⟪U x i,U x i⟫) = fun _ => (1:ℝ) :=
    funext fun x => by rw [real_inner_self_eq_norm_sq,h,one_pow]
  rw [a] at g
  have b := g.unique (hasDerivAt_const t 1)
  rw [real_inner_comm (U t i) (C i)] at b
  linarith only [b]

theorem incident_deriv (F : RealField N M) :
    HasDerivAt (fun x => 4*(∑ e, ⟪F e,U x e-U t e⟫) + 1/2*mass (U x-U t))
      (momentum F C) t := by
  have y := twice_mass_deriv (d.sub_const (U t))
  simp only [sub_self,momentum,Pi.zero_apply,inner_zero_left,mul_zero,sum_const_zero] at y
  have c : HasDerivAt (fun x => 1/2*mass (U x-U t)) 0 t := by
    convert y.const_mul (1/4:ℝ) using 1
    · funext x
      ring
    ring
  have j : HasDerivAt (fun x => 4*(∑ e, ⟪F e,U x e-U t e⟫)) (momentum F C) t := by
    simp only [mul_sum,momentum]
    apply HasDerivAt.fun_sum
    intro e _
    have k := ((hasDerivAt_const t (F e)).inner ℝ
      ((hasDerivAt_pi.mp d e).sub_const (U t e))).const_mul 4
    simpa only [inner_zero_left,add_zero] using k
  exact (j.add c).congr_deriv (add_zero _)

end KSVacuum.Physical.MicroEuler
