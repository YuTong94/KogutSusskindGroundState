import KSVacuum.CoverKernelSpanCopies
import KSVacuum.RootedJetGridLevel

/-!
# Common finite covers of unequal periodic quotients
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {k N M T n m l N' M' T' n' m' l' : ℕ}

private theorem offspring_dvd (u : Partition k N n) (v : Partition k N' n')
    (e : u.axis = v.axis) : N' ∣ N*n' := by
  have a := (repeat_period u.periodic n').knot 0
  have b := (repeat_period v.periodic n).knot 0
  rw [e,mul_comm n n',b] at a
  have d : N'*n = N*n' := by exact_mod_cast add_left_cancel a
  exact d ▸ dvd_mul_right N' n

/-- Two rectangular quotients of the same three infinite axes have
a common tiling even if no count divides the corresponding other one. -/
theorem common_tiling (P : Mesh k N M T n m l) (Q : Mesh k N' M' T' n' m' l')
    (e : P.east.axis = Q.east.axis) (f : P.north.axis = Q.north.axis)
    (g : P.time.axis = Q.time.axis) : MeshTiling Q (P.copiesAlong n' m' l') :=
  ⟨⟨dvd_mul_left ..,dvd_mul_left ..,dvd_mul_left ..⟩,
    ⟨offspring_dvd _ _ e,offspring_dvd _ _ f,offspring_dvd _ _ g⟩,e,f,g⟩

/-- Infinite input data used at any admissible periodic copy. -/
structure AxisResponses (c : ℝ) where
  d : ℕ
  g : AxisMap d
  f : AxisMap d
  D : Responses g f c

def GridLevel.axes {X Y : ℕ} [NeZero X] [NeZero Y] {c B β : ℝ} (U : GridLevel X Y c B β) :
    AxisResponses c := ⟨U.d,U.g,U.f,U.D⟩

end KSVacuum.Haar.Forest.Rect.Mesh
