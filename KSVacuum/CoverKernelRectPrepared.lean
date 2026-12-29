import KSVacuum.CoverKernelRectReady
import KSVacuum.CoverKernelMicroSeeds

/-!
# Choice of all constants for the two ranges from the microscopic analytic bounds
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace RectPlan
open Physical Physical.PW.Micro Physical.PW.Micro.Barrier MicroSlice MicroSlice.RootBounds

variable {m : ℕ} {r c B β R δ μ E ν D S W C : ℝ} {K : ℕ → ℕ → ℝ}
variable (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
  (w : MicroEuler.Slab r S c) (t : TimeWindow c W S physicalDrift)
  (e : 0 ≤ C) (coeff : UniformCoefficients r c S C) (h : RootBounds r c R δ μ E ν D K)
include hc sf r₀ small w t e coeff h

/-- The same microscopic list and chart constants work at every positive
cutoff and every physical aspect ratio. Only the smallness thresholds
are chosen after the number of earlier bands and the aspect bounds. -/
theorem prepared (hm : 0 < m) (large : 100 ≤ m)
    (q : WindowRatios (standardWindows m hm) B β) :
    ∃ τ P H L α A, 0 < τ ∧ 0 < α ∧ α ≤ τ ∧ 0 ≤ A ∧
      ∀ J : ℕ, 200 ≤ J → ∀ ρ, 0 < ρ → ∀ y U, 0 < y → 0 ≤ U →
        Weak.small (fun b => Ready m J hm B β τ P α A ρ c H L b y U) ∧
        Weak.small (fun x => Ready m J hm B β τ P α A ρ c H L (x/Weak.R x^2) (y*x) (U*x)) := by
  let H := initialPrice B β R δ μ E D K C
  let L := offsetPrice (constant r c)
  have p := tensorRate_pos h.rate
  obtain ⟨α,A,g,u,v,a⟩ := ranges q r₀ hc p (tensorPrice 1 R δ μ E K)
  refine ⟨tensorRate μ,tensorPrice 1 R δ μ E K,H,L,α,A,p,g,u,v,?_⟩
  intro J gJ ρ hρ y U py vU
  exact joint hc sf r₀ small g hρ gJ large vU py (a J H L ρ hρ y py)
    (h.seeds w t hρ e r₀ coeff py)

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
