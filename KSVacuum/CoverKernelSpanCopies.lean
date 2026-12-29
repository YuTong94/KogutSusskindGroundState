import KSVacuum.CoverKernelSpanFamily

/-!
# Step data and the sharp estimate on arbitrary rectangular repetitions
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized Linearized.Span
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {k n m l N M T X Y d : ℕ} (P : Mesh k N M T n m l)
  [NeZero n] [NeZero m] [NeZero N] [NeZero M] [NeZero X] [NeZero Y]
  {g f : AxisMap d} {c B β : ℝ}

/-- Repeat the mesh by independent factors in space and time. -/
def copiesAlong (P : Mesh k N M T n m l) (a b t : ℕ) :
    Mesh k (N*a) (M*b) (T*t) (n*a) (m*b) (l*t) :=
  ⟨copiedAxis P.east a,copiedAxis P.north b,copiedAxis P.time t⟩

omit [NeZero n] [NeZero m] [NeZero N] [NeZero M] in
theorem copiesAlong_tiling (a b t : ℕ) : MeshTiling P (P.copiesAlong a b t) :=
  ⟨⟨dvd_mul_right ..,dvd_mul_right ..,dvd_mul_right ..⟩,
    ⟨dvd_mul_right ..,dvd_mul_right ..,dvd_mul_right ..⟩,rfl,rfl,rfl⟩

theorem Successor.copiesAlong (q : P.Successor g f X Y c B β)
    (a b t : ℕ) [NeZero a] [NeZero b] :
    (P.copiesAlong a b t).Successor g f (X*a) (Y*b) c B β := by
  refine ⟨q.east,q.north,q.time,by rw [q.count,mul_right_comm],copied_family q.child a b,?_,?_⟩
  · obtain ⟨r,u,v,fam,e,h⟩ := q.parent
    exact ⟨r,u,v,copied_family fam a b,e,h⟩
  obtain ⟨L,o,nL,no,hX,hY,⟨s⟩,⟨w⟩⟩ := q.tiling
  exact ⟨L*(a*b),o*(a*b),inferInstance,inferInstance,
    mul_dvd_mul hX (dvd_mul_right ..),mul_dvd_mul hY (dvd_mul_left ..),
    ⟨copied_tiling s a (a*b) (dvd_mul_right ..)⟩,
    ⟨copied_tiling w b (a*b) (dvd_mul_left ..)⟩⟩

/-- Every copied step has the same aspect, testability and row exponent. -/
theorem StepData.copiesAlong (q : P.StepData g f X Y c B β)
    (a b t : ℕ) [NeZero a] [NeZero b] :
    (P.copiesAlong a b t).StepData g f (X*a) (Y*b) c B β :=
  ⟨q.grids.copiesAlong P a b t,q.cover,q.test,q.aspect,q.scale_bound,q.rate⟩

theorem StepData.replica (q : P.StepData g f X Y c B β) (i : ℕ) :
    (P.replica i).StepData g f (X*replicaFactor i) (Y*replicaFactor i) c B β :=
  q.copiesAlong P _ _ _

variable [NeZero l] [NeZero T]

theorem StepData.replica_sharp (q : P.StepData g f X Y c B β) (D : Responses g f c) (i : ℕ) :
    SharpEstimate (P.replica i) D B β :=
  (q.replica P i).sharp (P.replica i) D

end KSVacuum.Haar.Forest.Rect.Mesh
