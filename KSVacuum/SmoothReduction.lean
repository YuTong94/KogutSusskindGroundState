import KSVacuum.SmoothSeed
import KSVacuum.TaperScale
import KSVacuum.CellReduction

/-!
# Preparation using the coordinate formula of §7.1

The only extra input beyond the gap data is the single-well transfer
on its polynomial range, with its action on the Gaussian specified.
-/

noncomputable section
open Filter
namespace KSVacuum.Physical
open Ramp Poly Tensor Simulation Initialization Atlas
set_option maxRecDepth 8000

variable {N m S : ℕ} {hm : 1 < m} {X x C d : ℝ} {A : HeatSpectrum}
  {hn : 0 < N} (h : LinkBox d)

theorem SmoothCharts.localize (p : SmoothCharts h hm C) (hC : 30000 ≤ C) :
    Weak.small (fun x => ∀ {N : ℕ} (n : Size N), (N:ℝ) < (m:ℝ)^2*Weak.R x^2 →
      ∃ A, Nonempty (LocalData n.pos hm x C A)) := by
  apply (Well.fits_small C hC m).mono
  intro x hx _ t N n hN
  obtain ⟨A,e,_⟩ := p n hx (t hN)
  exact ⟨A,⟨e⟩⟩

theorem SmoothCharts.cells (p : SmoothCharts h hm C) (hX : 0 < X)
    (hC : 30000 ≤ C) : CellCharts hm X C := by
  filter_upwards [h.ready_eventually, well_scale hX hC m, eventually_ge_atTop 8,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (16*(1+X)/X)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (floorConstant m X)⁻¹)]
      with S r t hs hb hc
  obtain ⟨hS,hd,k⟩ := r
  refine ⟨hS,h.cellMap hS hd,k,?_⟩
  intro N hN n
  obtain ⟨A,e,hf⟩ := p n (initial_range hX hS).1 (t N hN).1
  exact ⟨A,e,e.smooth_cells h hX hS hN hd hs hc hb hf⟩

theorem smooth_reduction (hX : 0 < X) (hd : ∃ j : ℕ, m = 2^j)
    (a : AnalyticData hm X) (p : SmoothCharts h hm a.weak.C) :
    0 < sInf (pinned hm X) ∧ 0 < sInf (unpinning hm X) ∧
    ∃ (g : ℝ) (L : ℕ), 0 < g ∧ ∀ {N p : ℕ}, L ≤ N+p →
      ∃ (hS : 2 ≤ scale N p) (hN : N ≤ scale N p) (F : OneConversion (scale N p)),
        ∀ s : Size N, ∀ ε : ℝ, (1/2:ℝ)^p ≤ ε → ε ≤ 1 →
          FromCells s hm hX g ε (scale N p) p hS hN F :=
  cell_reduction hX hd a (p.cells h hX a.weak.bound)

end KSVacuum.Physical
