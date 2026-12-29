import KSVacuum.MicroEulerPower

/-!
# Magnetic work from the spatial supporting inequality on the unit sphere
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

theorem potential_differentiable :
    Differentiable ℝ (@ambientPotential N M _ _) := by
  unfold ambientPotential spatialSquare
  apply Differentiable.mul
  · exact differentiable_const _
  apply Differentiable.fun_sum
  intro i _
  apply Differentiable.norm_sq (𝕜 := ℝ)
  fun_prop

variable {U : ℝ → RealField N M} {t : ℝ} (d : HasDerivAt U C t)
  (b : ∀ x i, ‖U x i‖ = 1)
include d b

theorem magnetic_work (a : 0 ≤ m) (q : m ≤ 1/24) :
    HasDerivAt (fun x => m*ambientPotential (U x))
      (-momentum (incident (uniform N M m) (U t)) C) t := by
  let F := incident (uniform N M m) (U t)
  let R := fun x => 4*(∑ e, ⟪F e,U x e-U t e⟫) + 1/2*mass (U x-U t)
  have z : R t = 0 := by simp [R,mass]
  have k : IsLocalMin (fun x => m*ambientPotential (U x) + R x) t := by
    refine Eventually.of_forall fun x => ?_
    dsimp only
    rw [z,add_zero]
    have c : m*(ambientPotential (U t) - ambientPotential (U x)) ≤ R x :=
      magnetic_support (b t) (b x) a q
    linarith only [c]
  have f : DifferentiableAt ℝ (fun x => m * ambientPotential (U x)) t :=
    (differentiableAt_const m).mul ((potential_differentiable _).comp t d.differentiableAt)
  have e := k.hasDerivAt_eq_zero (f.hasDerivAt.add (incident_deriv d F))
  exact f.hasDerivAt.congr_deriv (eq_neg_of_add_eq_zero_left e)

theorem momentum_acceleration (m : ℝ) :
    momentum C (ambient (uniform N M m) (U t) C) =
      -momentum (incident (uniform N M m) (U t)) C := by
  rw [momentum,momentum,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [ambient,real_inner_comm _ (C i),inner_sub_left,real_inner_smul_left,
    sphere_orthogonal d b i]
  ring

end KSVacuum.Physical.MicroEuler
