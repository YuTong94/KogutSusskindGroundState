import KSVacuum.EllipticCoverEnergyFlowResponses

/-!
# Uniform positivity and exponential localization for every cell of the cover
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
open scoped ComplexOrder

def Cells (g f : AxisMap k) (c γ J : ℝ) :=
  Nonempty (Responses g f c) ∧
  ∀ (D : Responses g f c) (v : Energy.Lattice),
    (D.matrix v).PosSemidef ∧ Localized v γ J (D.matrix v)

include hc z e w in
theorem CompleteGrid.cells : Cells g f c (α/2/2/2) (matrixCost B α) :=
  ⟨responses z hc,fun D v => ⟨D.psd hc v,D.localized z hc e w v⟩⟩

theorem infinite_matrices {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : c₀ ≤ c₁) :
    ∃ γ J : ℝ, 0 < γ ∧ 0 ≤ J ∧
    ∀ {c : ℝ}, c ∈ Set.Icc c₀ c₁ →
      Cells identityAxis identityAxis c γ J ∧
      ∀ {n b : ℕ} (s p : Pattern n) (hb : 0 < b),
        Cells (s.axis hb) (p.axis hb) c γ J := by
  have u := h₀.trans_le h₁
  obtain ⟨α,w,r⟩ := common_rate (show 0 < 3/c₀+c₁ by positivity)
  refine ⟨_,matrixCost (3/c₀+c₁) α,half_pos (quarter_rate w).pos,
    mul_nonneg (densityCost_nonneg w.positive α) (sq_nonneg (shell (α/2/2/2))),?_⟩
  intro c q
  have p := h₀.trans_le q.1
  have e := (compact_parameters h₀ q 0).aspect
  exact ⟨(complete_unit p e w r).cells p e w,fun s u hb =>
    (complete_word s u hb p e w r).cells p e w⟩

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
