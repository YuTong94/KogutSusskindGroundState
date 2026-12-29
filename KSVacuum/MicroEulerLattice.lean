import KSVacuum.MicroEulerCorners
import KSVacuum.MicroEulerHessian

/-!
# Summing the plaquette first variation and bounding its global remainder
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open Finset

def firstFace (u v : RealField N M) (x : SpatialSite N M) : ℝ :=
  linearFace (u (x,.x)) (u (x+spatialStep .x,.y)) (u (x,.y)) (u (x+spatialStep .y,.x))
    (v (x,.x)) (v (x+spatialStep .x,.y)) (v (x,.y)) (v (x+spatialStep .y,.x))

def cross (u : RealField N M) (x : SpatialSite N M) : ℝ :=
  ⟪u (x,.x)*u (x+spatialStep .x,.y),u (x,.y)*u (x+spatialStep .y,.x)⟫

variable (u v : RealField N M)

theorem firstFace_sum (s : Charges N M) :
    ∑ x, s x * firstFace u v x = ∑ e, ⟪incident s u e,v e-u e⟫ := by
  let f := fun (x : SpatialSite N M) i => ⟪s x • upperQ u x i,v (x,i)-u (x,i)⟫
  let g := fun (x : SpatialSite N M) i =>
    ⟪s x • lowerQ u x i,v (x+spatialStep i.other,i)-u (x+spatialStep i.other,i)⟫
  have e : ∀ x, s x * firstFace u v x = corners f g x := by
    intro x
    simp only [f,g,corners,firstFace,linearFace,upperQ,lowerQ,Axis.other,real_inner_smul_left,
      mul_assoc,mul_add]
  simp only [e,corners_sum,f,g,sub_add_cancel,incident,inner_add_left]

variable (a : ∀ e, ‖u e‖ = 1)
include a

omit [NeZero N] [NeZero M] in
theorem square_cross (x : SpatialSite N M) : spatialSquare u x = 2-2*cross u x := by
  rw [spatialSquare,norm_sub_sq_real,norm_mul,norm_mul,a,a,a,a,cross]
  ring

theorem potential_support (b : ∀ e, ‖v e‖ = 1) :
    ambientPotential u - ambientPotential v ≤
      4 * ∑ x, firstFace u v x + 12 * ∑ e, ‖v e-u e‖^2 := by
  have h (x : SpatialSite N M) :
      2*spatialSquare u x - 2*spatialSquare v x ≤
        4*firstFace u v x + 6*cornerMass (v-u) x := by
    have q : cross v x - cross u x - firstFace u v x ≤ 3/2 * cornerMass (v-u) x :=
      face_remainder (a _) (a _) (a _) (a _) (b _) (b _) _ _
    rw [square_cross _ a,square_cross _ b]
    linarith only [q]
  have t := sum_le_sum (s := univ) fun x _ => h x
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,cornerMass_sum] at t
  simp only [Pi.sub_apply] at t
  unfold ambientPotential
  linarith only [t]

end KSVacuum.Physical.MicroEuler
