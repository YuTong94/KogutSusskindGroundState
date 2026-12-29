import KSVacuum.EllipticPeriodicFormTrace

/-!
# The three observed plaquette orientations in terms of prescribed rectangular links
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)
variable {X Y : VectorField (Rect T N M) 2} {g f : AxisMap k}
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
  [NeZero m] [NeZero l] {W : VectorField (Rect T m l) 2}
namespace Forms

variable (D : Columns g f T m l N M c) (h : N ∣ L) (q : M ∣ L) (F : Data T m l)
    (τ : ℤ) (i : Fin 3) (x y : ℤ)

def surface (F : Data T m l) (τ : ℤ) (i : Fin 3) : PlaneC :=
  fun x y => F (τ,i,x,y)

def spatialFace (F : Data T m l) (τ x y : ℤ) :=
  turn x y (surface F τ 0) (surface F τ 1)

def timeFace (F : Data T m l) (τ : ℤ) (i : Fin 3) (x y : ℤ) :=
  surface F (τ+1) i x y - surface F τ i x y - jump i x y (surface F τ 2)

omit [NeZero N] [NeZero M] in
theorem Columns.surface_eq :
    (fun x y => link g f i x y (track h q k c (D.lift F) (-(τ:Fin T))).field) =
      surface F τ i := by
  funext x y
  have a := congrFun (D.read F) (τ,i,x,y)
  rw [prescribed_at] at a
  change Exhaustion.spatial g f i (Walk.periodic (component i L
    (track h q k c (D.lift F) (-(τ:Fin T))).field)) x y = _
  refine Eq.trans ?_ a
  apply congrArg (fun U => Exhaustion.spatial g f i U x y)
  funext r s
  change D.lift F i (project h q (clock (-(τ:Fin T)),r,s)) = _
  rw [clock_int]
  exact congrArg (D.lift F i) (project_grid h q T (τ,r,s))

omit [NeZero N] [NeZero M] in
theorem Columns.spatial_eq :
    loop g f x y (track h q k c (D.lift F) (-(τ:Fin T))).field = spatialFace F τ x y := by
  rw [loop,D.surface_eq h q F τ 0,D.surface_eq h q F τ 1]
  rfl

omit [NeZero N] [NeZero M] in
theorem Columns.time_eq :
    let S := track h q k c (D.lift F)
    face g f i x y (S (-(τ:Fin T))).field (S (-(τ:Fin T)-1)).field = timeFace F τ i x y := by
  dsimp only [face,timeFace]
  rw [← D.surface_eq h q F (τ+1) i,← D.surface_eq h q F τ i,← D.surface_eq h q F τ 2]
  rw [Int.cast_add,Int.cast_one,neg_add_rev,add_comm,← sub_eq_add_neg]

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
