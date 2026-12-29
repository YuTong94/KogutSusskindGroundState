import KSVacuum.EllipticCoverEnergyFlowControl

/-!
# Coarse plaquettes are exactly the magnetic trace and integrated electric components
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

namespace Flow

open PeriodicGrid Fin.CommRing
variable {r : ℕ} {g f g' f' : AxisMap k} {j : Index}
  {B c α R t : ℝ} {a : Fin 3} {x y τ u v : ℤ}
  {X Y : VectorField Energy.Lattice 2}
open PeriodicGrid.Forms
variable {S : Finset Point} {v : Energy.Lattice} {U : Coeff}
variable (g f : AxisMap k) (τ x y : ℤ) (X : Fields₂) (c t : ℝ)

def horizontal (F : Coeff) (τ x y : ℤ) :=
  turn x y (fun i j => F (τ,0,i,j)) (fun i j => F (τ,1,i,j))

def vertical (F : Coeff) (a : Fin 3) (τ x y : ℤ) :=
  F (τ+1,a,x,y) - F (τ,a,x,y) - jump a x y (fun i j => F (τ,2,i,j))

def flux (t : ℝ) :=
  reading g f true true x y τ (inside axes k c t X 2)

def line (a : Fin 3) (t : ℝ) :=
  reading g f (decide (a=0)) (decide (a=1)) x y τ (inside axes k c t X a)

theorem flux_zero : horizontal (coarse g f X) τ x y = flux g f τ x y X c 0 := by
  rw [flux,inside,start]
  change _ = reading g f true true x y τ (magnetic axes k X)
  rw [magnetic,map_sub,reading_x,reading_y]
  rfl

theorem read_shift (a b : Bool) (V : Signal Energy.Lattice 2) :
    reading g f a b x y τ (move axes.time V) = reading g f a b x y (τ+1) V := by
  let P := AddMonoidHom.id Energy.Lattice
  change (k:ℂ)*readC g f a b (slice P (move (Energy.image P axes).time V) τ) x y = _
  rw [time_plus]
  rfl

variable {c}

theorem line_integral (hc : 0 < c) (hi : a ≠ 2) :
    vertical (coarse g f X) a τ x y = ∫ t in (0:ℝ)..1, line g f τ x y X c a t := by
  have u := time_angle g f x y τ (show Level k k 1 from ⟨g.large,le_rfl,mul_one _⟩) c 0 X hi
  simp only [temporalAngle,side,zero_add,end_hilbert k hc X hi,trajectory_start,read_shift,
    temporalRead,lineRead,← reading_scan] at u
  exact u

theorem line_cont (c : ℝ) (a : Fin 3) : Continuous (line g f τ x y X c a) :=
  (reading g f _ _ x y τ).continuous.comp (continuous_component axes k c X a)

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
