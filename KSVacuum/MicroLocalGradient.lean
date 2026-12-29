import KSVacuum.MicroLocalMatchedSum
import KSVacuum.MicroLocalTwoPeriods
import KSVacuum.MicroLocalDecomposition

/-!
# Tiling comparison for the gradient of the extensive coefficient
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open scoped Quaternion RealInnerProductSpace
open Physical Physical.PW.Micro Physical.MicroEuler
open Atlas
variable {N M T : ℕ} [NeZero N] [NeZero M]
  {r S δ c : ℝ} {U V : Edge N M T → GroupQ}
variable {n m l : ℕ} [NeZero n] [NeZero m] {h : ParentTiling n m l N M T}
open Locality Finset
variable {x : Input n m} {a : SpatialSite N M} {j : ℕ} {k z p q C D : ℝ}
  {f g : Source n m} {F G : Source N M}
variable {u : ℕ}

def Matching (h : ParentTiling n m l N M T) (j : ℕ) (r k p C : ℝ) (u : ℕ) : Prop :=
  ∀ e : SpatialEdge N M, Parallel h j r k p e.1 C
    (edgeCoeff r u (downEdge h e)) (edgeCoeff r u e)

theorem decomposition_gradient_value (d : Decomposition r z q C u)
    (s : Small r) (v : k < z) (e : SpatialEdge n m) (i : Fin 3)
    (b : Box r k x) :
    angularC e i (coeff r u) x = ∑ j, angularC e i (edgeCoeff r u j) x := by
  have w : coeff r u =ᶠ[𝓝 x] (fun y => ∑ j, edgeCoeff r u j y) :=
    (b.neighborhood s v).mono fun _ g => d.total g
  rw [angularC,w.fderiv_eq]
  exact source_sum_deriv (fun m => (d.edge m).smooth (b.mono s v.le)) _

theorem Matching.gradient (w : Matching h j r z (faster p) C u)
    (d : Decomposition r z (faster p) C u)
    (s : Small r) (b : Level k) (t : k < z) (v : Level p)
    (fit : FitsWindow n m l (4*j)) (e : SpatialEdge N M) (i : Fin 3) :
    Parallel h j r k p e.1 (chargeSum r k z p C)
      (angularC (downEdge h e) i (coeff r u)) (angularC e i (coeff r u)) := by
  refine ⟨d.gradient s t b v (downEdge h e) i,d.gradient s t b v e i,?_⟩
  intro x hx
  have hy := repeat_box h hx
  rw [decomposition_gradient_value d s t _ _ hx,decomposition_gradient_value d s t _ _ hy]
  apply paired_whole (h := h) (a := e.1) fit v
    (mark_decay (fun j => d.edge j) s t b v.faster_level.pos v.count hx (downEdge h e) i)
    (mark_decay (fun j => d.edge j) s t b v.faster_level.pos v.count hy e i)
  intro g hg
  exact ((w g).angular s b t v.faster_level.pos fit (e := e) hg.symm i).change hx

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
