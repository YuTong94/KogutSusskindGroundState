import KSVacuum.EllipticCoverEnergyFlowPotential

/-!
# Every compactly supported coarse gradient has a zero-action lift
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

def axisStep (a : Fin 3) : Energy.Lattice := ![axes.x,axes.y,axes.time] a

theorem tip_eq (j : Index) : tip j = origin j + axisStep j.2.1 := by
  rcases j with ⟨τ,a,x,y⟩
  fin_cases a <;> simp [origin,axisStep,axes,tip]

def incident (I : Finset Energy.Lattice) :=
  univ.biUnion fun i : Fin 3 =>
    (I.image (extractAt i)) ∪ I.image (fun z => extractAt i (z-axisStep i))

theorem origin_incident (h : origin j ∈ I) : j ∈ incident I := by
  apply mem_biUnion.mpr
  exact ⟨j.2.1,mem_univ _,mem_union_left _ (mem_image.mpr ⟨_,h,rfl⟩)⟩

theorem tip_incident (h : tip j ∈ I) : j ∈ incident I := by
  refine mem_biUnion.mpr ⟨j.2.1,mem_univ _,mem_union_right _ (mem_image.mpr ⟨_,h,?_⟩)⟩
  rw [tip_eq,add_sub_cancel_right]
  rfl

theorem gradient_trunc :
    trunc (incident I) (gradient (cutoff I W)) = gradient (cutoff I W) := by
  funext i
  by_cases h : i ∈ incident I
  · simp [trunc,h]
  simp [trunc,h,gradient,cutoff,mt (origin_incident I) h,mt (tip_incident I) h]

include hc in
theorem Responses.exact_lift :
    Achieves g f c (trunc (incident I) (gradient (cutoff I W)))
      (exactForm axes k (D.potential W I)) := by
  constructor
  · rw [gradient_trunc,exact_coarse,D.scalar]
  intro Y _
  rw [exact_zero]
  exact action_nonneg axes k hc Y

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
