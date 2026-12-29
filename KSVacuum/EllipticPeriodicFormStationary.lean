import KSVacuum.EllipticPeriodicFamily
import KSVacuum.EllipticCoverEnergyMaps

/-!
# Exact stationary equations after centering a general link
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

variable {g' f' : AxisMap k} {x y τ : ℤ}

def dual (v : Response g f c B α a) (T m l : ℕ) :=
  periodicField T m l v.summable

omit [NeZero T] [NeZero N] [NeZero M] [NeZero m] [NeZero l] in
theorem centered_equation (v : Response g f c B α a) (hc : 0 < c) :
    Equilibrium g f c (v.field T N M) (dual v T m l) :=
  fun Z D e => dual_work (Energy.quotient T N M) (Energy.quotient T m l)
    (X := pack v.control.abs) (W := pack v.summable) hc v.forces Z D e

omit [NeZero T] [NeZero N] [NeZero M] [NeZero m] [NeZero l] in
theorem rebase_data (w : Based g g' x) (u : Based f f' y)
    (e : rectRead g f Y = Energy.onCover T m l W) (τ : ℤ) :
    rectRead g' f' (reposition (base g f τ x y) Y) =
      Energy.onCover T m l (reposition (Energy.quotient T m l (τ,x,y)) W) := by
  funext z
  rw [w.constraint u,e]
  change W z.2.1 (Energy.quotient T m l ((z.1,z.2.2)+(τ,x,y))) = _
  rw [map_add]
  rfl

omit [NeZero T] [NeZero N] [NeZero M] [NeZero m] [NeZero l] in
theorem translated_equation (w : Based g g' x) (u : Based f f' y)
    (hc : 0 < c) (r : Equilibrium g' f' c X W) (τ : ℤ) :
    Equilibrium g f c (reposition (-(base g f τ x y)) X)
      (reposition (-(Energy.quotient T m l (τ,x,y))) W) := by
  intro Z D e
  rw [← moved_work _ k hc (base g f τ x y),undo,r _ _ (rebase_data w u e τ)]
  congr 1
  exact sum_congr rfl fun i _ => move_left _ (D i) (W i)

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
