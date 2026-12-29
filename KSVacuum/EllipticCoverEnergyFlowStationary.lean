import KSVacuum.EllipticCoverEnergyFlowMatrices

/-!
# All minimizing impulse fields are stationary against every invisible variation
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

def coarse (g f : AxisMap k) : Fields₂ →ₗ[ℂ] Coeff where
  toFun X := read g f (flat X)
  map_add' X Y := read_add g f (flat X) (flat Y)
  map_smul' r X := read_smul g f r (flat X)

def force (k : ℕ) (c : ℝ) (V : Fields₂) : Fields₂ →ₗ[ℂ] ℂ :=
  (testMap V).comp (operatorMap axes k c)

def Stationary (g f : AxisMap k) (c : ℝ) (X : Fields₂) :=
  ∀ V, coarse g f V = 0 → force k c V X = 0

theorem Stationary.result (hc : 0 < c) (h : Stationary g f c X)
    (u : coarse g f Y = coarse g f X) :
    action axes k c X ≤ action axes k c Y ∧
      (action axes k c Y ≤ action axes k c X → EqualFaces axes k Y X) :=
  minimum axes k hc X Y (h _ (by rw [map_sub,u,sub_self]))

include hc z in
theorem Pulse.stationary (h : Pulse g f c j X) : Stationary g f c X := by
  rcases j with ⟨τ,a,x,y⟩
  obtain ⟨g',f',p,q,m,⟨D⟩⟩ := z x y a
  let r := (τ,g.t x,f.t y)
  let W := embed D.control.abs
  have u : coarse g' f' (reposition r X) = coarse g' f' W :=
    ((center_iff p q).mpr h.1).trans D.constraint.symm
  have o := cover_minimum (X := W) (V := embed D.summable) hc m D.forces u
  have l : action axes k c (reposition r X) ≤ action axes k c W := by
    have t := h.2 _ (attain p q m hc D τ).1
    rw [moved_action _ _ hc] at t ⊢
    exact t
  obtain ⟨b,d,e⟩ := o.2 l
  intro V hv
  have y : coarse g' f' (reposition r V) = 0 := by
    funext i
    exact (recenter p q V τ i).trans (congrFun hv _)
  have t := orthogonal (X := W) (Y := reposition r V + W) (V := embed D.summable) m
    (show coarse g' f' (reposition r V + W) = coarse g' f' W by rw [map_add,y,zero_add])
    D.forces hc
  rw [add_sub_cancel_right,green] at t
  change work V (operator axes k c X) = 0
  rw [← moved_work axes k hc r,green,b,d,e]
  exact t

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
