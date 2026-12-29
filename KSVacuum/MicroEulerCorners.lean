import KSVacuum.MicroEulerAmbient

/-!
# Summing the four oriented corners including repeated links on short tori
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open Finset

def corners (f g : SpatialSite N M → Axis → ℝ) (x : SpatialSite N M) :=
  f x .x + g x .y + f x .y + g x .x

theorem edge_sum (f : SpatialEdge N M → ℝ) :
    ∑ e, f e = ∑ x : SpatialSite N M, (f (x,.x) + f (x,.y)) := by
  rw [Fintype.sum_prod_type f]
  change ∑ x : SpatialSite N M, ∑ i ∈ ({Axis.x,Axis.y} : Finset Axis), f (x,i) = _
  simp only [sum_insert (by simp : Axis.x ∉ ({Axis.y} : Finset Axis)),sum_singleton]

theorem corners_sum (f g : SpatialSite N M → Axis → ℝ) :
    ∑ x, corners f g x =
      ∑ e : SpatialEdge N M, (f e.1 e.2 + g (e.1-spatialStep e.2.other) e.2) := by
  have a (i : Axis) : ∑ x, g (x-spatialStep i.other) i = ∑ x, g x i := by
    simp only [sub_eq_add_neg]
    exact Equiv.sum_comp (Equiv.addRight (-spatialStep i.other)) (fun x => g x i)
  rw [edge_sum]
  simp only [corners,sum_add_distrib,a]
  abel

def cornerMass (u : RealField N M) (x : SpatialSite N M) : ℝ :=
  ‖u (x,.x)‖^2 + ‖u (x+spatialStep .x,.y)‖^2 +
    ‖u (x,.y)‖^2 + ‖u (x+spatialStep .y,.x)‖^2

theorem cornerMass_sum (u : RealField N M) :
    ∑ x, cornerMass u x = 2 * ∑ e, ‖u e‖^2 := by
  have a := corners_sum (fun x i => ‖u (x,i)‖^2) (fun x i => ‖u (x+spatialStep i.other,i)‖^2)
  simp only [sub_add_cancel,← two_mul,← mul_sum] at a
  exact a

end KSVacuum.Physical.MicroEuler
