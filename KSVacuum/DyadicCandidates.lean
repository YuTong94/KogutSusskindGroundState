import KSVacuum.CellPath

/-!
# Simultaneous midpoint runs for every dyadic parameter
-/

noncomputable section
open Filter
namespace KSVacuum.Physical
open Ramp Poly Tensor Simulation Initialization Measurement.Selection
set_option maxRecDepth 8000

variable {N m S p : ℕ} {hm : 1 < m} {X g ε : ℝ}

namespace AllRatios

variable (s : Size N) (hX : 0 < X) (hS : 2 ≤ S) (hN : N ≤ S)
  (F : OneConversion S) (hc : 34816 * D X ≤ (S:ℝ)^4)

def warm (i : Choice S) : Register s.pos S :=
  let h := (ratio_range i).1
  (Candidate.exactLists s.pos h hX hS hN hc).run (initialRegister s.pos h hX hS hN F)

theorem contract (i : Choice S) : ‖warm s hX hS hN F hc i‖ ≤ 1 :=
  (Candidate.contract _ _).trans (initial_norm _ _ _ _ _ _)

theorem run_at (i : Choice S) (hi : ratio i = m) (hm : 1 < m) :
    warm s hX hS hN F hc i =
      (Candidate.exactLists s.pos hm hX hS hN hc).run (initialRegister s.pos hm hX hS hN F) := by
  subst m
  rfl

def Prepared (hm : 1 < m) (g ε : ℝ) (p : ℕ) :=
  ∃ _ : Nonempty (Choice S), ∃ f : Endpoint s.pos hm X (finalGap X g) ε (twiceSpin S),
    f.Selected p (warm s hX hS hN F hc) (contract s hX hS hN F hc)

theorem apply_all (h : FromCells s hm hX g ε S p hS hN F) :
    Prepared s hX hS hN F hc hm g ε p := by
  obtain ⟨i,hi,f,_,k⟩ := h
  exact ⟨⟨i⟩,f,k _ _ _ (run_at s hX hS hN F hc i hi hm)⟩

end AllRatios

end KSVacuum.Physical
