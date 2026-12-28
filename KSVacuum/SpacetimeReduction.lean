import KSVacuum.PhysicalReference
import KSVacuum.MicroReduction

/-!
# Both ranges on the same microscopic spacetime law

The open estimates in the two ranges concern measures of histories,
effective actions and the comparison charts, without separate
operator, trace or slab hypotheses.
-/

noncomputable section
open Filter
namespace KSVacuum.Physical
open Ramp Poly Tensor Simulation Initialization Atlas
set_option maxRecDepth 8000
set_option maxHeartbeats 200000

variable {m : ℕ} {hm : 1 < m} {X : ℝ}


namespace Microscopic

structure CompactInput (hm : 1 < m) (x₀ X : ℝ) where
  K : ℕ
  w : Bands.Costs
  histories : ∀ {N : ℕ} (s : Size N), K ≤ N → ∀ {x : ℝ} (hx : 0 < x), x ∈ Set.Icc x₀ X →
    Nonempty (Compact (by have := s.four; omega : 2 ≤ N) hm hx w x₀)

def CompactInput.bare {x₀ : ℝ} (d : CompactInput hm x₀ X) : BareCompact hm x₀ X where
  K := d.K
  w := d.w
  bands := by
    intro N n hN x hx a
    obtain ⟨r⟩ := d.histories n hN hx a
    exact r.bare _ _

end Microscopic
open Microscopic

theorem spacetime_reduction (hX : 0 < X) (hm' : 36 ≤ m) (hd : ∃ j : ℕ, m = 2^j)
    (a : WeakInput hm)
    (cpt : ∀ x₀, 0 < x₀ → x₀ ≤ X → Nonempty (CompactInput hm x₀ X)) :
    0 < sInf (pinned hm X) ∧ 0 < sInf (unpinning hm X) ∧
    ∃ (g : ℝ) (L : ℕ), 0 < g ∧ ∀ {N p : ℕ}, L ≤ N+p →
      ∃ (hS : 2 ≤ scale N p) (hN : N ≤ scale N p) (F : OneConversion (scale N p)),
        ∀ s : Size N, ∀ ε : ℝ, (1/2:ℝ)^p ≤ ε → ε ≤ 1 →
          FromCells s hm hX g ε (scale N p) p hS hN F :=
  history_reduction hX hm' hd a.histories fun x₀ h h' => (cpt x₀ h h').map CompactInput.bare

end KSVacuum.Physical
