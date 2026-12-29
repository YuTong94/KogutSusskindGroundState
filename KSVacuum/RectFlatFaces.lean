import KSVacuum.RectFlatColors
import KSVacuum.EllipticPeriodicFormEstimate

/-!
# Matching the three curvature components with the spatial and temporal cell traces
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas Folding
variable {k n m l r N M T : ℕ}
variable {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (x : Vert N M T) (i j : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T]
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid.Forms Fin.CommRing
variable (a : Fin 3) (τ u v : ℤ)

def data (A : Edge N M T → ℍ) (a : Fin 3) : Data T N M :=
  fun z => colour (A ((z.2.2.1,z.2.2.2,ZMod.finEquiv T z.1),z.2.1)) a

omit [NeZero N] [NeZero M] in
theorem surface_data :
    surface (data A a) τ i u v = colour (A ((u,v,τ),i)) a := by
  simp only [surface,data,map_intCast]

omit [NeZero N] [NeZero M] in
theorem spatial_data :
    spatialFace (data A a) τ u v = colour (curl (u,v,τ) 0 1 A) a := by
  simp [spatialFace,turn,surface_data,curl,step,colour_add,colour_sub]
  ring

omit [NeZero N] [NeZero M] in
theorem time_data (h : i ≠ 2) :
    timeFace (data A a) τ i u v = colour (curl (u,v,τ) 2 i A) a := by
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;>
    simp [timeFace,jump,surface_data,curl,step,colour_add,colour_sub] <;> ring

end KSVacuum.Haar.Forest.Rect.Linearized
