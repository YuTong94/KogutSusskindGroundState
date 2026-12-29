import KSVacuum.CoverKernelSpanTimeBox
import KSVacuum.RootedJetResponseTower
import KSVacuum.CoverKernelSpanCopies

/-!
# Exact translation of the infinite response row on one parent-time step
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Linearized
open Uneven
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
open scoped Quaternion
variable {k n m l N M T : ℕ} {P : Mesh k N M T n m l}
  {u z : Energy.Lattice}
open Hessian.Coordinates
variable {n₀ m₀ l₀ X₀ Y₀ X Y d : ℕ}
  [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  [NeZero X] [NeZero Y]
  {g f : AxisMap d} {c B β γ J α A : ℝ} {D : Responses g f c}
  (w : Window k) (s : P.StepData g f X Y c B β)
  (p : 0 < α) (lγ : 0 < γ) (cells : Assignment D γ J (8192*B))
  (size : FitsWindow n m l (depthAt w α A γ J B)) (pA : 0 ≤ A)

attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
attribute [local irreducible] childPrice parentPrice higherPrice chartRadius
open Filter
attribute [local irreducible] coverBoxRow

include s p lγ cells size pA

/-- Both finite responses use the corresponding translated input column.
Their equality already holds on every replica, before passing to the limit. -/
theorem StepData.moved_row (x r : Energy.Lattice) (i q : Series.Slot) :
    let z := Energy.stride k N M r
    let u := Energy.stride 1 n m r
    P.responseLimit w α A γ J B D (x+z) (Energy.offset z i.1,i.2) (Energy.offset u q.1,q.2) =
      P.responseLimit w α A γ J B D x i q := by
  intro z u
  unfold responseLimit
  apply congrArg (fun a : ℕ → ℝ => limUnder atTop a)
  funext j
  let a : ParentTiling N M 1 (N*replicaFactor j) (M*replicaFactor j) (T*replicaFactor j) :=
    ⟨dvd_mul_right ..,dvd_mul_right ..,one_dvd _⟩
  have zero : a.vertex (project _ _ _ z) = 0 := by
    rw [a.vertex_project]
    refine Prod.ext ?_ (Prod.ext ?_ (Subsingleton.elim _ _)) <;> simp [z,project,Energy.stride]
  have h : TimeMove (P.replica j) u z := (P.time_move s.grids.time r).replica j
  change (P.replica j).coverBoxRow w α A γ J B D j ((P.replica j).coverOwner (x+z)) (x+z)
      (Energy.offset z i.1,i.2) (Energy.offset u q.1,q.2) =
    (P.replica j).coverBoxRow w α A γ J B D j ((P.replica j).coverOwner x) x i q
  rw [h.owner]
  exact h.box w (s.replica P j) p lγ cells ((P.replica_tiling j).parent.fits size) pA
    a zero s.grids.child.east.toRepeats s.grids.child.north.toRepeats j _ x i q

end KSVacuum.Haar.Forest.Rect.Mesh
