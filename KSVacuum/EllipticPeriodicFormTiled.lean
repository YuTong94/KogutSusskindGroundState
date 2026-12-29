import KSVacuum.EllipticPeriodicFormCoincidence
import KSVacuum.EllipticPeriodicReadback

/-!
# The repeated intermediate stencil agrees with the probe at all integer sites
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

omit [NeZero L] in
theorem tiled_axis (h : g.Repeats m L) (d : m ∣ o) (b : Bool) (U : ZMod L → ℝ) :
    cycle (g.read b L o U) = g.sample b (cycle U) := by
  obtain ⟨a,rfl⟩ := d
  have r := (cycle_period (g.read b L m U)).nat_mul a
  rw [mul_comm,← Nat.cast_mul,Cascade.cover h] at r
  funext i
  exact reduce_cycle r i

include hx hy ex ey
omit [NeZero L] in
theorem tiled_real (a b : Bool) (U : Uneven.Plane L) :
    Uneven.average g f a b L o U x y = readR g f a b (fun z w : ℤ => U z w) x y := by
  change cycle (g.read a L o (fun z => cycle (f.read b L o (U z)) y)) x = _
  simp_rw [tiled_axis hy ey]
  rw [tiled_axis hx ex]
  rfl

include mx my in
theorem tiled_link (V : Fields L) :
    (repeatedRead hx hy mx my ex ey).link i V (x,y) = link g f i x y V := by
  let a := decide (i = 0)
  let b := decide (i = 1)
  let U := node L (component i L V)
  change node o (stencil g f L o a b (component i L V)) x y =
    (k:ℂ) * readC g f a b (fun z w : ℤ => U z w) x y
  rw [stencil_apply]
  apply congrArg ((k:ℂ) * ·)
  apply Complex.ext
  · exact tiled_real hx hy ex ey x y a b (realPart U)
  exact tiled_real hx hy ex ey x y a b (Uneven.imaginary U)

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
