import KSVacuum.RectBlockLines
import KSVacuum.EllipticPeriodicFormClockCover

/-!
# The compressed data on every retained time plane
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas TreeChart Multiplicative Mesh Finset
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid.Forms Fin.CommRing
open Exhaustion.Energy
variable {k n m l N M T : ℕ}
  (g : Partition k N n) (f : Partition k M m)
  (x y τ : ℤ) (a : Fin 3) (U : Exhaustion.PlaneR)
  (P : Mesh k N M T n m l) (A : Edge N M T → ℍ)
  (i : Fin 3) (v : Vert N M T) (e : Edge n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero k]
  (Q : Mesh k N M (l*k) n m l) (Z : Edge N M (l*k) → ℍ)
  (h : Ordinary Q.east) (d : Ordinary Q.north) (s : ∀ τ, Q.time.axis.t τ = τ*k)

def layer (Z : Edge N M (l*k) → ℍ) (a i : Fin 3) (τ : ℤ) (j : ℕ) : Exhaustion.PlaneR :=
  fun x y => colour (Z ((x,y,((τ*k:ℤ):ZMod (l*k))+j),i)) a

theorem upper_space (u w : AxisMap k) (b : i ≠ 2) :
    upper u w (data Z a) (τ,i,x,y) =
      ((k * Exhaustion.readR u w (decide (i = 0)) (decide (i = 1)) (layer Z a i τ 0) x y : ℝ) : ℂ) := by
  rw [PeriodicGrid.Forms.upper,rectRead,Exhaustion.read]
  refine Eq.trans (congrArg (fun r => Exhaustion.spatial u w i r x y) ?_) (spatial_real x y (layer Z a i τ 0) i u w)
  funext z q
  simp only [Exhaustion.planeAt,shrink_on,b,↓reduceIte,layer]
  change (colour (Z ((z,q,ZMod.finEquiv _ ((ZMod.finEquiv _).symm _)),i)) a : ℂ) = _
  simp

theorem upper_time (u w : AxisMap k) :
    upper u w (data Z a) (τ,2,x,y) =
      ((k * Exhaustion.readR u w false false
        (fun z b => (k:ℝ)⁻¹ * ∑ j ∈ range k, layer Z a 2 τ j z b) x y : ℝ) : ℂ) := by
  rw [PeriodicGrid.Forms.upper,rectRead,Exhaustion.read]
  refine Eq.trans (congrArg (fun r => Exhaustion.spatial u w 2 r x y) ?_)
    (spatial_real x y (fun z b => (k:ℝ)⁻¹ * ∑ j ∈ range k, layer Z a 2 τ j z b) 2 u w)
  funext z q
  rw [Exhaustion.planeAt,shrink_on,ite_eq_left rfl,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_natCast,Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  change (colour (Z ((z,q,ZMod.finEquiv _ ((ZMod.finEquiv _).symm _)),2)) a : ℂ) = _
  simp [layer]

end KSVacuum.Haar.Forest.Rect.Linearized
