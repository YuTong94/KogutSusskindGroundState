import KSVacuum.WeakQuotientSpatialShear
import KSVacuum.WeakQuotientGramDet
import KSVacuum.WeakMicroField

/-!
# The based Laplacian determines the spatial tree Jacobian
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.Weak.Gaussian.Spatial

open Matrix
open scoped Quaternion

open Hodge Oscillator Initialization QuotientVolume
variable {N M : ℕ} (hn : 0 < N) (r : Plan N M)

open LinearMap (toMatrix')

/-- In tree order the map from (based scalar, transverse mode) to all
spatial links factors into two triangular matrices. The incoming tree
rows pair with the based scalar and carry determinant one. -/
def joint (x : ℝ) : Matrix (Slot hn) (Slot hn) ℝ :=
  fromBlocks (toMatrix' (incident hn)) 0 (toMatrix' (remaining hn)) (toMatrix' (treeMatrix hn r x)) *
  fromBlocks 1 (toMatrix' (adjust hn r x)) 0 1

theorem joint_det (x : ℝ) :
    (joint hn r x).det = (treeMatrix hn r x).det := by
  rw [joint,det_mul,det_fromBlocks_zero₁₂,det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix',LinearMap.det_toMatrix',incident_det,det_one,det_one,
    one_mul,one_mul,mul_one]

theorem joint_apply (x : ℝ) (w : Slot hn → ℝ) :
    joint hn r x *ᵥ w =
      rows hn (grad hn (w ∘ Sum.inl) + Y hn r x (w ∘ Sum.inr)) := by
  rw [joint,← mulVec_mulVec,← recombine,map_add,residual_rows]
  simp only [fromBlocks_mulVec,zero_mulVec,one_mulVec,zero_add,add_zero,
    LinearMap.toMatrix'_mulVec]
  funext i
  cases i with
  | inl u =>
    rw [Pi.add_apply,Sum.elim_inl,Sum.elim_inl,Pi.zero_apply,add_zero]
    rfl
  | inr u => rfl

theorem joint_norm {x : ℝ} (hx : 0 < x) (w : Slot hn → ℝ) :
    (joint hn r x *ᵥ w) ⬝ᵥ (joint hn r x *ᵥ w) =
    (w ∘ Sum.inl) ⬝ᵥ basedLaplacian hn *ᵥ (w ∘ Sum.inl) +
      x * ∑ i : Index N, (w (.inr i))^2 := by
  have a : Angular (grad hn (w ∘ Sum.inl) + Y hn r x (w ∘ Sum.inr)) := by
    intro v i
    rw [Pi.add_apply,Pi.add_apply,Quaternion.re_add,grad_angular,Y_skew,add_zero]
  rw [joint_apply,rows_total hn a,basedLaplacian_energy]
  exact (Linear.mass_gradient_add (Y_orthogonal hn r x (w ∘ Sum.inr))
    (based_periodic hn (w ∘ Sum.inl))).trans
      (congrArg (_ + ·) (Micro.Y_kinetic hn r (w ∘ Sum.inr) hx))

theorem tree_squared {x : ℝ} (hx : 0 < x) :
    (treeJacobian hn r x)^2 = (basedLaplacian hn).det * x^Fintype.card (Index N) := by
  rw [treeJacobian,sq_abs,← joint_det]
  exact det_joint x _ (basedLaplacian_pos hn) _ (joint_norm hn r hx)

end KSVacuum.Weak.Gaussian.Spatial
