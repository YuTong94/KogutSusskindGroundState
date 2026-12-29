import KSVacuum.EllipticCoverEnergyFlowAllCells

/-!
# Uniform bounds (19) and (29) on nonperiodic words with arbitrary positive later factors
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

def Estimates (g f : AxisMap k) (c γ C J K : ℝ) :=
  PathRows g f c γ C ∧ Nonempty (Responses g f c) ∧
    ∀ D : Responses g f c, Assignment D γ J K

include hc z e w in
theorem CompleteGrid.estimates (q : Testable g f) :
    Estimates g f c (α/2/2/2) (cost B α) (matrixCost B α) (8192*B) :=
  ⟨(z.rows hc e w).angles.paths hc,responses z hc,fun D => D.assignment z hc e w q⟩

theorem infinite_cells {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : c₀ ≤ c₁) :
    ∃ γ C J K : ℝ, 0 < γ ∧ 0 ≤ C ∧ 0 ≤ J ∧ 0 < K ∧
    ∀ {c : ℝ}, c ∈ Set.Icc c₀ c₁ →
      Estimates identityAxis identityAxis c γ C J K ∧
      ∀ {n b : ℕ} (s p : Pattern n) (hb : 0 < b),
        Estimates (s.axis hb) (p.axis hb) c γ C J K := by
  have u := h₀.trans_le h₁
  obtain ⟨α,w,r⟩ := common_rate (show 0 < 3/c₀+c₁ by positivity)
  refine ⟨_,_,matrixCost (3/c₀+c₁) α,_,half_pos (quarter_rate w).pos,cost_nonneg w,
    mul_nonneg (densityCost_nonneg w.positive α) (sq_nonneg (shell (α/2/2/2))),
    mul_pos (by norm_num : (0:ℝ) < 8192) w.positive,?_⟩
  intro c q
  have p := h₀.trans_le q.1
  have e := (compact_parameters h₀ q 0).aspect
  exact ⟨(complete_unit p e w r).estimates p e w testable_unit,fun s u hb =>
    (complete_word s u hb p e w r).estimates p e w (testable_word s u hb)⟩

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
