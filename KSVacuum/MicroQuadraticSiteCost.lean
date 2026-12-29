import KSVacuum.MicroQuadraticRoot
import KSVacuum.MicroLocalFamily
import KSVacuum.VarianceCostFinite

/-!
# Uniform derivative estimates for the single-site action on the path space
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

namespace Locality
open Perturbed.Variance.Roots

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {z : E} {K L : ℕ → ℝ} {f g : E → RealLine} {p w : E → RealPath N M}

theorem product_cost (a : Costed K z f) (b : Costed L z g) :
    Costed (mixedProduct K L) z (fun y => f y * g y) :=
  a.bilinear b (ContinuousLinearMap.mul ℝ RealLine) (ContinuousLinearMap.opNorm_mul_le ..)

def squarePrice (K : ℕ → ℝ) (n : ℕ) :=
  ‖total‖ * (‖post qScalar‖ * mixedProduct K (fun j => ‖post qReverse‖ * K j) n)

theorem square_cost (a : Costed K z f) :
    Costed (squarePrice K) z (fun y => total (squareTrack (f y))) := by
  have h := product_cost a (cost_linear a (post qReverse) le_rfl)
  exact cost_linear (cost_linear h (post qScalar) le_rfl) total le_rfl

theorem component_cost (u : Costed K z p) (e : SpatialEdge N M) :
    Costed K z (fun y => coordinate e (p y)) := by
  apply u.post (coordinate e)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [one_mul]
  exact (ContinuousMap.norm_le _ (norm_nonneg y)).mpr fun t =>
    (norm_le_pi_norm (y t) e).trans (y.norm_coe_le_norm t)

def facePrice (K : ℕ → ℝ) (n : ℕ) := mixedProduct K K n + mixedProduct K K n

theorem face_cost (u : Costed K z p) (x : SpatialSite N M) :
    Costed (facePrice K) z (fun y => squarePath x (p y)) :=
  (product_cost (component_cost u (x,.x)) (component_cost u (x + spatialStep .x,.y))).sub
    (product_cost (component_cost u (x,.y)) (component_cost u (x + spatialStep .y,.x)))

def actionPrice (c : ℝ) (K : ℕ → ℝ) (n : ℕ) :=
  |c⁻¹| * (|(2:ℝ)| * (((univ : Finset Axis).card:ℝ) * squarePrice K n) +
    |c^2| * (|(2:ℝ)| * squarePrice (facePrice K) n))

theorem action_cost (u : Costed K z p) (v : Costed K z w) (c : ℝ) (x : SpatialSite N M) :
    Costed (actionPrice c K) z (fun y => siteAction c (p y) (w y) x) := by
  have a := Costed.finsetBound (f := fun i y => total (squareTrack (coordinate (x,i) (w y))))
    univ (fun i _ => square_cost (component_cost v (x,i)))
  have b := square_cost (face_cost u x)
  have h := ((a.smul 2 le_rfl).add ((b.smul 2 le_rfl).smul (c^2) le_rfl)).smul c⁻¹ le_rfl
  simp only [smul_eq_mul] at h
  simp only [siteAction,div_eq_inv_mul]
  exact h

end Locality

end KSVacuum.Physical.MicroEuler
