import KSVacuum.VarianceSymmetryLift
import KSVacuum.RectInfluenceCut

/-!
# Repetition of parent-link angles and restriction to the unique local lift
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian.Coordinates
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {n m l N M T L J R : ℕ} (v : Energy.Lattice)


/-- Divisibility of the three physical periods. The projections use
the space, space, time ordering of the rectangular vertex coordinates. -/
structure ParentTiling (n m l N M T : ℕ) : Prop where
  east : n ∣ N
  north : m ∣ M
  time : l ∣ T

namespace ParentTiling
variable (h : ParentTiling n m l N M T)

def vertex (x : Vert N M T) : Vert n m l :=
  (ZMod.castHom h.east (ZMod n) x.1,ZMod.castHom h.north (ZMod m) x.2.1,
    ZMod.castHom h.time (ZMod l) x.2.2)

def edge (i : Edge N M T) : Edge n m l := (h.vertex i.1,i.2)

theorem vertex_project : h.vertex (project N M T v) = project n m l v := by
  simp only [vertex,TreeChart.project,map_intCast]

theorem edge_linkAt (e : Index) : h.edge (linkAt N M T e) = linkAt n m l e := by
  simp only [edge,linkAt,vertex_project]

variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

def angles : (Edge n m l → Color) →L[ℝ] (Edge N M T → Color) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (h.edge i)

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem angles_apply (X : Edge n m l → Color) (i : Edge N M T) :
    h.angles X i = X (h.edge i) := rfl

theorem angles_norm : ‖h.angles‖ ≤ 1 := by
  refine h.angles.opNorm_le_bound zero_le_one fun X => ?_
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm X (h.edge i)

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem angles_shift (X : Edge n m l → Color) :
    shiftedParent 1 (h.angles X) = shiftedParent 1 X ∘ h.edge := rfl

def localAngles (R : ℕ) := (keep (project N M T v) R).comp h.angles

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem localAngles_apply (X : Edge n m l → Color) (i : Edge N M T) :
    h.localAngles v R X i =
      if Near R (project N M T v) i.1 then X (h.edge i) else 0 := by
  rw [localAngles,ContinuousLinearMap.comp_apply,keep_apply,h.angles_apply]

theorem localAngles_norm (R : ℕ) : ‖h.localAngles v R‖ ≤ 1 := by
  refine (h.localAngles v R).opNorm_le_bound zero_le_one fun X => ?_
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [localAngles_apply]
  split
  · exact norm_le_pi_norm X _
  simp

end ParentTiling

end KSVacuum.Haar.Forest.Rect.Mesh
