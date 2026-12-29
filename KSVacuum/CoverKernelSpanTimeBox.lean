import KSVacuum.CoverKernelSpanTimeUnique
import KSVacuum.CoverKernelSpanTimeEnergy
import KSVacuum.RootedJetResponse
import KSVacuum.VarianceRootDeckImpulse

/-!
# Covariance of finite response rows under compatible translations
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

include s p lγ cells size pA

theorem TimeMove.box (b : TimeMove P u z)
    (a : ParentTiling n₀ m₀ l₀ N M T) (zero : a.vertex (project N M T z) = 0)
    (q₁ : g.Repeats n₀ X₀) (q₂ : f.Repeats m₀ Y₀)
    (L : ℕ) (v x : Energy.Lattice) (i q : Series.Slot) :
    P.coverBoxRow w α A γ J B D L (v+u) (x+z)
      (Energy.offset z i.1,i.2) (Energy.offset u q.1,q.2) =
      P.coverBoxRow w α A γ J B D L v x i q := by
  have h := P.response_least w p lγ s.grids.child.east.toRepeats
    s.grids.child.north.toRepeats s.cover s.aspect cells s.rate.positive size pA
  let R := boxDirection n m l L (v+u) (Energy.offset u q.1,q.2)
  have e : R ∘ movedEdge n m l u = boxDirection n m l L v q :=
    translate_impulse n m l L v u q.1 (axis q.2)
  have r := b.least a q₁ q₂ s.cover s.aspect cells lγ zero (h R)
  rw [e] at r
  exact (moved_reading x z i (h R).1).symm.trans
    (s.least_reading P r (h (boxDirection n m l L v q)) x i)

end KSVacuum.Haar.Forest.Rect.Mesh
