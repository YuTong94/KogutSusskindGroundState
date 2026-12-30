import KSVacuum.WeakQuotientIncidence
import KSVacuum.WeakGaussianPrimitive

/-!
# The longitudinal translation in the transverse change of variables
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.Weak.Gaussian.Spatial

open Matrix
open scoped Quaternion

open Hodge Oscillator Initialization QuotientVolume
variable {N M : ℕ} (hn : 0 < N) (r : Plan N M)

def primitiveSlots : Links →ₗ[ℝ] Gauge hn where
  toFun A := record hn (Linear.primitive hn A)
  map_add' A B := by
    funext ⟨v,i⟩
    change part (primitiveAt hn (liftSite v.val) (A+B)) i = _
    rw [map_add]
    fin_cases i <;> rfl
  map_smul' c A := by
    funext ⟨v,i⟩
    change part (primitiveAt hn (liftSite v.val) (c • A)) i = _
    rw [map_smul]
    fin_cases i <;> rfl

def adjust (x : ℝ) : Mesh.Vector N →ₗ[ℝ] Gauge hn :=
  (primitiveSlots hn).comp ((Oscillator.field hn).comp (√x • expansion hn r))

theorem adjust_grad (x : ℝ) (y : Mesh.Vector N) :
    grad hn (adjust hn r x y) = Linear.gradient (Linear.primitive hn (Y hn r x y)) := by
  let A := Y hn r x y
  change Linear.gradient (based hn (record hn (Linear.primitive hn A))) = _
  exact congrArg Linear.gradient (funext (record_recover hn (Linear.primitive_periodic hn A)
    (primitive_origin hn A) (primitive_angular hn (Y_skew hn r x y))))

theorem recombine (x : ℝ) (g : Gauge hn) (y : Mesh.Vector N) :
    grad hn (g+adjust hn r x y) + Linear.treeMap hn (Y hn r x y) =
      grad hn g + Y hn r x y := by
  rw [map_add,adjust_grad]
  let A := Y hn r x y
  change grad hn g + Linear.gradient (Linear.primitive hn A) +
    (A - Linear.gradient (Linear.primitive hn A)) = grad hn g + A
  abel

theorem residual_rows (x : ℝ) (y : Mesh.Vector N) :
    rows hn (Linear.treeMap hn (Y hn r x y)) =
      Sum.elim (0 : Gauge hn) (treeMatrix hn r x y) := by
  funext s
  rcases s with ⟨v,i⟩|i
  · rw [rows_tree]
    let u := √x • expansion hn r y
    have a : Y hn r x y = Oscillator.field hn u := rfl
    let e := parentEdge v.val
    rw [a,← recover_tree hn]
    change part (Coordinates.branchFill hn (fill hn (B₀ hn u)) ()
      (Coordinates.index hn (liftSite e.1),e.2)) i = 0
    rw [Coordinates.index_lift,Coordinates.branchFill,dite_eq_left
      (show Haar.onTree (e.1,e.2) from (parent_tree hn v.val v.property).1)]
    fin_cases i <;> rfl
  · rfl

end KSVacuum.Weak.Gaussian.Spatial
