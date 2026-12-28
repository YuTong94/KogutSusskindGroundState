import KSVacuum.DirectGap

/-!
# Uniform gap and preparation from the unpinned histories and three charts

In the large-count weak regime the physical observations are constructed
from Haar measure and the Gaussian reference is an explicit finite integral.
Only the longer time requires plaquette tails and a half-strength comparison.
-/

noncomputable section
open Filter
namespace KSVacuum.Physical
open Ramp Poly Tensor Simulation Initialization Atlas
set_option maxRecDepth 8000

variable {m : ℕ} {hm : 1 < m} {X C d : ℝ} {h : LinkBox d}

structure DirectHistories (hm : 1 < m) where
  q : Oscillator.Threshold
  c : ℝ
  positive : 0 < c
  p : Weak.Constants m q c
  count : 3*p.chart.C ≤ p.D
  large : 2 ≤ p.K
  histories : Weak.small (fun x => ∀ (hx : 0 < x) {N : ℕ} (d : Size N),
    (m:ℝ)^2*Weak.R x^2 ≤ N → ∃ (g : Weak.Split m hm N x) (hδ : 0 < c*g.b/x),
      Nonempty (MatchData d p g hx hδ))

namespace DirectHistories
variable (a : DirectHistories hm)

def lower := min (7/10) (Weak.gapBound a.q)

theorem lower_pos : 0 < a.lower := lt_min (by norm_num) (Weak.positive a.q)

theorem large_count (hm' : 36 ≤ m) :
    Weak.small (fun x => ∀ {N : ℕ} (n : Size N),
      (m:ℝ)^2*Weak.R x^2 ≤ N → Weak.gapBound a.q ≤ gap n.pos hm x 1) := by
  have k := terminal_size a.positive a.count a.large hm
  have u := (a.p.ready hm a.positive).and (Weak.control hm a.p.params)
  apply ((a.histories.and k).and (u.and (Weak.mesh_ready a.q m a.positive))).mono
  rintro x hx _ ⟨⟨b,s⟩,⟨r,t⟩,msh⟩ N d hn
  obtain ⟨g,hδ,⟨e⟩⟩ := b hx d hn
  exact e.gap hm' a.positive (s g) r t (msh g.b g.grid.cut.pos g.grid.cut.le)

theorem uniform (hm' : 36 ≤ m) (hC : 30000 ≤ C) (p : SmoothCharts h hm C) :
    Weak.small (fun x => ∀ {N : ℕ} (n : Size N), a.lower ≤ gap n.pos hm x 1) := by
  have lw := (Well.small_count hm hm' hC).and (p.localize h hC)
  apply (lw.and (a.large_count hm')).mono
  rintro x _ _ ⟨⟨b,u⟩,v⟩ N n
  rcases lt_or_ge (N:ℝ) ((m:ℝ)^2*Weak.R x^2) with hN|hN
  · obtain ⟨S,⟨e⟩⟩ := u n hN
    rw [gap_eq n.pos hm e.physical]
    exact (min_le_left _ _).trans (b n.pos S hN e.evidence)
  · exact (min_le_right _ _).trans (v n hN)

end DirectHistories

theorem direct_reduction (hX : 0 < X) (hm' : 36 ≤ m) (hd : ∃ j : ℕ, m = 2^j)
    (hC : 30000 ≤ C) (p : SmoothCharts h hm C) (a : DirectHistories hm)
    (cpt : ∀ x₀, 0 < x₀ → x₀ ≤ X → Nonempty (BareCompact hm x₀ X)) :
    0 < sInf (pinned hm X) ∧ 0 < sInf (unpinning hm X) ∧
    ∃ (g : ℝ) (L : ℕ), 0 < g ∧ ∀ {N p : ℕ}, L ≤ N+p →
      ∃ (hS : 2 ≤ scale N p) (hN : N ≤ scale N p) (F : OneConversion (scale N p)),
        ∀ s : Size N, ∀ ε : ℝ, (1/2:ℝ)^p ≤ ε → ε ≤ 1 →
          FromCells s hm hX g ε (scale N p) p hS hN F := by
  obtain ⟨g,b⟩ := bare_path hX a.lower_pos (a.uniform hm' hC p) cpt
  obtain ⟨l,r⟩ := b.infima hX
  obtain ⟨L,k⟩ := eventually_atTop.mp (cell_schedule hX b hm' hd hC (p.cells h hX hC))
  refine ⟨b.positive.trans_le l,b.positive.trans_le r,g,L,b.positive,?_⟩
  intro N p hl
  have hN : N ≤ scale N p := by unfold scale; omega
  obtain ⟨hS,F,hF⟩ := k (scale N p) (by unfold scale; omega)
  exact ⟨hS,hN,F,fun s => hF N hN s p (by unfold scale; omega)⟩

end KSVacuum.Physical
