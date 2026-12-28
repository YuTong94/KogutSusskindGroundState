import KSVacuum.CellPath
import KSVacuum.DirectReduction

/-!
# Reduction with just the large-count and compact-coupling inputs

The gap and digital starting state in the small-count window have
been proved directly for the Haar-space Kogut–Susskind form.
-/

noncomputable section
open Filter
namespace KSVacuum.Physical
open Ramp Poly Tensor Simulation Initialization Atlas
set_option maxRecDepth 8000
set_option maxHeartbeats 200000

variable {N m S : ℕ} {hm : 1 < m} {X x C K d t g : ℝ} {A : HeatSpectrum}
  {hn : 0 < N}

theorem DirectHistories.pinned_weak (a : DirectHistories hm) (hm' : 36 ≤ m) :
    Weak.small (fun x => ∀ {N : ℕ} (n : Size N), a.lower ≤ gap n.pos hm x 1) := by
  apply ((Physical.small_count hm hm').and (a.large_count hm')).mono
  rintro x _ _ ⟨b,v⟩ N n
  rcases lt_or_ge (N:ℝ) ((m:ℝ)^2*Weak.R x^2) with hN|hN
  · exact (min_le_left _ _).trans (b n.pos (by have := n.four; omega) hN)
  · exact (min_le_right _ _).trans (v n hN)

theorem history_reduction (hX : 0 < X) (hm' : 36 ≤ m) (hd : ∃ j : ℕ, m = 2^j)
    (a : DirectHistories hm)
    (cpt : ∀ x₀, 0 < x₀ → x₀ ≤ X → Nonempty (BareCompact hm x₀ X)) :
    0 < sInf (pinned hm X) ∧ 0 < sInf (unpinning hm X) ∧
    ∃ (g : ℝ) (L : ℕ), 0 < g ∧ ∀ {N p : ℕ}, L ≤ N+p →
      ∃ (hS : 2 ≤ scale N p) (hN : N ≤ scale N p) (F : OneConversion (scale N p)),
        ∀ s : Size N, ∀ ε : ℝ, (1/2:ℝ)^p ≤ ε → ε ≤ 1 →
          FromCells s hm hX g ε (scale N p) p hS hN F := by
  obtain ⟨g,b⟩ := bare_path hX a.lower_pos (a.pinned_weak hm') cpt
  obtain ⟨l,r⟩ := b.infima hX
  obtain ⟨L,k⟩ := from_path hX b hm' hd
  exact ⟨b.positive.trans_le l,b.positive.trans_le r,g,L,b.positive,k⟩

end KSVacuum.Physical
