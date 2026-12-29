import KSVacuum.EllipticPeriodicFormTiled

/-!
# Intermediate circulations agree on every representative of the common output square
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

variable {o : ℕ} [NeZero o] (hx : g.Repeats m L) (hy : f.Repeats l L)
  (mx : ColumnMass g m L) (my : ColumnMass f l L) (ex : m ∣ o) (ey : l ∣ o)
  (i : Fin 3) (x y : ℤ)

omit [NeZero o] in
theorem east_value (v : Nodes o) :
    difference 1 0 o v (x,y) = v (↑(x+1:ℤ),y) - v (x,y) := by
  rw [forward_east]
  simp [Elliptic.east,Prod.mk_add_mk]

omit [NeZero o] in
theorem north_value (v : Nodes o) :
    difference 1 1 o v (x,y) = v (x,↑(y+1:ℤ)) - v (x,y) := by
  rw [forward_north]
  simp [Elliptic.north,Prod.mk_add_mk]

include hx hy mx my ex ey

theorem tiled_space (c : ℝ) (Q U : Slice L) :
    (repeatedRead hx hy mx my ex ey).spatialFace k c 0 Q U (x,y) = loop g f x y Q.field := by
  rw [Readback.spatialFace,path_zero]
  simp only [PiLp.sub_apply,east_value,north_value,tiled_link,loop,turn]

theorem tiled_time (c : ℝ) (Q U : Slice L) (hi : i ≠ 2) :
    (repeatedRead hx hy mx my ex ey).temporalFace k c 1 0 i Q U (x,y) =
      face g f i x y Q.field U.field := by
  let J := repeatedRead hx hy mx my ex ey
  rw [Readback.temporalFace,zero_add,path_one,path_zero]
  change (J.link i U.field - J.link i Q.field - difference 1 i o (J.link 2 Q.field)) (x,y) = _
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;>
    simp only [J,PiLp.sub_apply,east_value,north_value,tiled_link,face,jump,
      show (1:Fin 3) ≠ 0 by decide,↓reduceIte]

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
