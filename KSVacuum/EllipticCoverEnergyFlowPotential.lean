import KSVacuum.EllipticCoverEnergyFlowActual

/-!
# Lifting a scalar potential from the temporal components of the impulse responses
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
variable (z : CompleteGrid g f c B α) (hc : 0 < c) (e : scale c ≤ B) (w : Rate B α)
    (D : Responses g f c) (v : Energy.Lattice)
variable (J : Finset Index) (F : Coeff)
variable (W : Energy.Lattice → ℂ) (I : Finset Energy.Lattice)

def origin (j : Index) : Energy.Lattice := (j.1,j.2.2)

def tip (j : Index) : Energy.Lattice :=
  let z := origin j
  ![(z.1,z.2.1+1,z.2.2),(z.1,z.2.1,z.2.2+1),(z.1+1,z.2)] j.2.1

def gradient (W : Energy.Lattice → ℂ) : Coeff := fun j => W (tip j) - W (origin j)

def scalar (g f : AxisMap k) (V : Signal Energy.Lattice 2) (z : Energy.Lattice) :=
  (k:ℂ) * readC g f false false (slice (AddMonoidHom.id Energy.Lattice) V z.1) z.2.1 z.2.2

theorem exact_coarse (V : Signal Energy.Lattice 2) :
    coarse g f (exactForm axes k V) = gradient (scalar g f V) := by
  funext ⟨τ,a,x,y⟩
  let P := AddMonoidHom.id Energy.Lattice
  change (k:ℂ) * readC g f (decide (a = 0)) (decide (a = 1))
    (slice P (exactForm (image P axes) k V a) τ) x y = _
  fin_cases a
  · change (k:ℂ) * readC g f true false (slice P (Energy.grad k (image P axes).x V) τ) x y =
      scalar g f V (τ,x+1,y) - scalar g f V (τ,x,y)
    rw [grad_x,complex_east,mul_sub]
    rfl
  · change (k:ℂ) * readC g f false true (slice P (Energy.grad k (image P axes).y V) τ) x y =
      scalar g f V (τ,x,y+1) - scalar g f V (τ,x,y)
    rw [grad_y,complex_north,mul_sub]
    rfl
  change (k:ℂ) * readC g f false false (slice P (Energy.move (image P axes).time V - V) τ) x y =
    scalar g f V (τ+1,x,y) - scalar g f V (τ,x,y)
  rw [slice_sub,time_plus,complex_sub,mul_sub]
  rfl

def cutoff (I : Finset Energy.Lattice) (W : Energy.Lattice → ℂ) (z : Energy.Lattice) :=
  if z ∈ I then W z else 0

def Responses.potential :=
  D.lift (I.image (extractAt 2)) (W ∘ origin) 2

theorem Responses.scalar :
    Flow.scalar g f (D.potential W I) = cutoff I W := by
  funext s
  have r := congrFun (D.read (I.image (extractAt 2)) (W ∘ origin)) (extractAt 2 s)
  have a : extractAt 2 s ∈ I.image (extractAt 2) ↔ s ∈ I :=
    by simp [mem_image,(extract_injective 2).eq_iff]
  simp only [trunc,a] at r
  exact r

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
