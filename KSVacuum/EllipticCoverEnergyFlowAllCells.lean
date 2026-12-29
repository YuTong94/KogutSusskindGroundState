import KSVacuum.EllipticCoverEnergyFlowBoundaryValues

/-!
# Positive cell assignment and local trace on the infinite cover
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
variable {F G : Coeff} {γ C : ℝ} {M : Matrix Index Index ℂ}
open scoped ComplexOrder

def TraceAt (F : Coeff) (τ x y : ℤ) (r : ℝ) :=
  ‖horizontal F τ x y‖^2 ≤ r ∧
  ∀ a, a ≠ 2 → ‖vertical F a τ x y‖^2 ≤ r

include hc z e w in
theorem Responses.trace (q : Testable g f) (h : BoundedData F) (τ x y : ℤ) :
    TraceAt F τ x y (8192*B * ∑ u ∈ hood (τ,x,y), D.value (τ,u) F) := by
  have l := (tendsto_const_nhds (x := 8192*B)).mul (D.patch_limit z hc e w τ x y h)
  constructor
  · exact le_of_tendsto_of_tendsto ((D.horizontal_limit τ x y F).norm.pow 2) l
      (Eventually.of_forall fun _ => horizontal_bound g f τ x y _ q hc e)
  intro a p
  exact le_of_tendsto_of_tendsto ((D.vertical_limit τ x y F a).norm.pow 2) l
    (Eventually.of_forall fun _ => vertical_bound g f τ x y _ q hc e p)

structure Assignment (D : Responses g f c) (γ J K : ℝ) : Prop where
  psd : ∀ v, (D.matrix v).PosSemidef
  weight : ∀ v, Localized v γ J (D.matrix v)
  gradients : ∀ v W, PolynomialGrowth W → ∀ i,
    HasSum (fun j => gradient W j * D.matrix v i j) 0
  real : ∀ v F, BoundedData F → pairing (D.matrix v) F F = (D.value v F : ℂ)
  positive : ∀ v F, BoundedData F → 0 ≤ D.value v F
  face : ∀ F, BoundedData F → ∀ τ x y,
    TraceAt F τ x y (K * ∑ u ∈ hood (τ,x,y), D.value (τ,u) F)
  attained : ∀ J F, ∃ (X : Fields₂) (A : Path k c X), A.Solves g f (trunc J F)
  physical : ∀ v J F {X : Fields₂} (A : Path k c X), A.Solves g f (trunc J F) →
    contract J J (D.matrix v) F F = (A.part g f v : ℂ)

include hc z e w in
theorem Responses.assignment (q : Testable g f) :
    Assignment D (α/2/2/2) (matrixCost B α) (8192*B) where
  psd := D.psd hc
  weight := D.localized z hc e w
  gradients := D.gradient_zero z hc e w
  real v _ := D.value_real z hc e w v
  positive v _ := D.value_nonneg z hc e w v
  face _ := D.trace z hc e w q
  attained J F := ⟨_,_,D.solves z hc J F⟩
  physical v J F _ A := D.actual z hc v J F A

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
