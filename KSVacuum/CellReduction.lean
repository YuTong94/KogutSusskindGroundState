import KSVacuum.CellSeed

/-!
# A preparation schedule with a specified digit sampler

The same one-link isometry works for every lattice size at a given
schedule scale. Only the successful candidate is constrained.
-/

noncomputable section
open Filter
namespace KSVacuum.Physical
open Ramp Poly Tensor Simulation Initialization
set_option maxRecDepth 8000

variable {m : ℕ} {hm : 1 < m} {X C g : ℝ}

theorem cell_schedule (hX : 0 < X) (h : PathBound hm X g) (hm' : 36 ≤ m)
    (hd : ∃ j : ℕ, m = 2^j) (hC : 30000 ≤ C) (hc : CellCharts hm X C) :
    ∀ᶠ S : ℕ in atTop, ∃ (hS : 2 ≤ S) (F : OneConversion S),
      ∀ N, ∀ hN : N ≤ S, ∀ s : Size N, ∀ p ≤ S, ∀ ε : ℝ,
        (1/2:ℝ)^p ≤ ε → ε ≤ 1 → FromCells s hm hX g ε S p hS hN F := by
  filter_upwards [search_eventually hX h hd (by norm_num : (0:ℝ) ≤ 3),
    LocalData.projected_eventually hX hm hm' hC,hc,eventually_ge_atTop 10,
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (digitConstant (floorConstant m X)))] with S a b k h10 ht
  have h1 : 1 ≤ (S:ℝ) := by exact_mod_cast (show 1 ≤ S by omega)
  obtain ⟨hS,f,r,t⟩ := k
  obtain ⟨F,hF⟩ := conversion_exists hS r
  refine ⟨hS,F,?_⟩
  intro N hN s p hp ε he he'
  obtain ⟨i,hi,z,B,d,ne,acc⟩ := a N hN s p hp ε he he'
  obtain ⟨A,e,w⟩ := t N hN s
  have hw := e.from_cells hX hS hN (ht.trans (le_self_pow₀ h1 (by decide : 2 ≠ 0))) h10 hF w
  exact ⟨i,hi,z,ne,fun c => acc c _ (initial_norm s.pos hm hX hS hN F)
    (e.perturbed_seed hS hw (b N hN s.pos e d).2)⟩

theorem cell_reduction (hX : 0 < X) (hd : ∃ j : ℕ, m = 2^j)
    (d : AnalyticData hm X) (hc : CellCharts hm X d.weak.C) :
    0 < sInf (pinned hm X) ∧ 0 < sInf (unpinning hm X) ∧
    ∃ (g : ℝ) (L : ℕ), 0 < g ∧ ∀ {N p : ℕ}, L ≤ N+p →
      ∃ (hS : 2 ≤ scale N p) (hN : N ≤ scale N p) (F : OneConversion (scale N p)),
        ∀ s : Size N, ∀ ε : ℝ, (1/2:ℝ)^p ≤ ε → ε ≤ 1 →
          FromCells s hm hX g ε (scale N p) p hS hN F := by
  obtain ⟨g,h⟩ := path_bound hX d
  obtain ⟨a,b⟩ := h.infima hX
  obtain ⟨L,k⟩ := eventually_atTop.mp (cell_schedule hX h d.large hd d.weak.bound hc)
  refine ⟨h.positive.trans_le a,h.positive.trans_le b,g,L,h.positive,?_⟩
  intro N p hl
  have hN : N ≤ scale N p := by unfold scale; omega
  obtain ⟨hS,F,hF⟩ := k (scale N p) (by unfold scale; omega)
  exact ⟨hS,hN,F,fun s => hF N hN s p (by unfold scale; omega)⟩

end KSVacuum.Physical
