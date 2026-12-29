import KSVacuum.EllipticCoverEnergyFlowProbe

/-!
# The seven-cell neighborhood contains every point in a shifted face stencil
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
variable (g f : AxisMap k) (τ x y : ℤ) (a b₀ : Bool) (V : Signal Energy.Lattice 2)

def hood (v : Energy.Lattice) : Finset Point :=
  Icc (v.2.1-7) (v.2.1+7) ×ˢ Icc (v.2.2-7) (v.2.2+7)

def pieces (v : Energy.Lattice) :=
  (hood v).sigma fun z => offsets g f (v.1,z)

def point (τ : ℤ) (i : Σ _ : Point, Point) :=
  atOffset (corner g f (τ,i.1)) i.2

def patchNorm (v : Energy.Lattice) (V : Signal Energy.Lattice 2) :=
  √(∑ z ∈ hood v, ‖restrictCell g f (v.1,z) V‖^2)

theorem pieces_sum (v : Energy.Lattice) :
    ∑ i ∈ pieces g f v, ‖V (point g f v.1 i)‖^2 =
      ∑ z ∈ hood v, ‖restrictCell g f (v.1,z) V‖^2 := by
  rw [pieces,sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.norm_sq_eq,← sum_attach (offsets g f (v.1,i))]
  rfl

theorem near_cell (h : (u - g.t x).natAbs ≤ 4*k) (i : ℤ) (b : (x-i).natAbs ≤ 1) :
    g.cell u ∈ Icc (i-7) (i+7) := by
  have s := axis_dist g u x
  have t : (g.cell u-x).natAbs ≤ 6 :=
    Nat.le_of_mul_le_mul_left (by omega : k * (g.cell u-x).natAbs ≤ k*6) g.large
  rw [mem_Icc]
  omega

def selectPiece (z : Point) : Σ _ : Point, Point :=
  ⟨(g.cell z.1,f.cell z.2),(z.1-g.t (g.cell z.1),z.2-f.t (f.cell z.2))⟩

theorem piece_at (z : Point) :
    point g f τ (selectPiece g f z) = (τ,z) := by
  simp [point,corner,atOffset,selectPiece]

theorem piece_mem (z : Point) (h : (z.1 - g.t x).natAbs ≤ 4*k)
    (p : (z.2 - f.t y).natAbs ≤ 4*k) (i j : ℤ) (a : (x-i).natAbs ≤ 1) (b : (y-j).natAbs ≤ 1) :
    selectPiece g f z ∈ pieces g f (τ,i,j) := by
  simp only [pieces,mem_sigma,selectPiece,hood,mem_product,offsets,mem_Ico]
  refine ⟨⟨near_cell g x h i a,near_cell f y p j b⟩,?_⟩
  have w := g.cell_spec z.1
  have q := f.cell_spec z.2
  omega

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
