import KSVacuum.BareRange
import KSVacuum.SmoothReduction

/-!
# The gap and digital preparation from three analytic inputs

The regular histories need only one admissible split at each count.
There is no spectral decomposition input in either history argument.
-/

noncomputable section
open Filter
namespace KSVacuum.Physical
open Ramp Poly Tensor Simulation Initialization Atlas
set_option maxRecDepth 8000

variable {m : ℕ} {hm : 1 < m} {X C d : ℝ} {h : LinkBox d}

structure HistoryData (hm : 1 < m) where
  q : Oscillator.Threshold
  c : ℝ
  positive : 0 < c
  p : Weak.Constants m q c
  histories : Weak.small (fun x => ∀ (hx : 0 < x) {N : ℕ} (n : Size N),
    (m:ℝ)^2*Weak.R x^2 ≤ N → ∃ g : Weak.Split m hm N x,
      Nonempty (Weak.Evidence p n.pos g (mkBox n hm hx zero_le_one).spectrum))

namespace HistoryData
variable (a : HistoryData hm)

def lower := min (7/10) (Weak.gapBound a.q)

theorem lower_pos : 0 < a.lower := lt_min (by norm_num) (Weak.positive a.q)

theorem uniform (hm' : 36 ≤ m) (hC : 30000 ≤ C) (p : SmoothCharts h hm C) :
    Weak.small (fun x => ∀ {N : ℕ} (n : Size N), a.lower ≤ gap n.pos hm x 1) := by
  have lw := (Well.small_count hm hm' hC).and (p.localize h hC)
  have hi := (Weak.from_experiments hm hm' a.p a.positive).and a.histories
  apply (lw.and hi).mono
  rintro x hx _ ⟨⟨b,u⟩,v,d⟩ N n
  rcases lt_or_ge (N:ℝ) ((m:ℝ)^2*Weak.R x^2) with hN|hN
  · obtain ⟨S,⟨e⟩⟩ := u n hN
    rw [gap_eq n.pos hm e.physical]
    exact (min_le_left _ _).trans (b n.pos S hN e.evidence)
  · obtain ⟨g,⟨e⟩⟩ := d hx n hN
    let k := mkBox n hm hx zero_le_one
    change a.lower ≤ gap n.pos hm k.x k.u
    rw [gap_eq n.pos hm k.diagonal]
    exact (min_le_right _ _).trans (v n.pos g k.spectrum e)

end HistoryData

theorem bare_reduction (hX : 0 < X) (hm' : 36 ≤ m) (hd : ∃ j : ℕ, m = 2^j)
    (hC : 30000 ≤ C) (p : SmoothCharts h hm C) (a : HistoryData hm)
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
