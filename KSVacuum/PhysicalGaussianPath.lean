import KSVacuum.PhysicalThermalPath
import KSVacuum.CoverKernelLayerPair
import KSVacuum.WeakHalfRealizes

/-!
# Reduction of the pinned gap to the Gaussian integrals of the two schedules
-/

noncomputable section
open Filter Topology
namespace KSVacuum.Physical

open Haar.Forest.Rect.Slices Haar.Forest.Rect.Mesh.RunPlan Haar.Forest.Rect.Mesh.MicroSlice

variable {m : ℕ} {hm : 1 < m} {c J : ℝ} {θ : Oscillator.Threshold}

/-- All inputs are quadratic. No physical action, chart estimates, tail bounds
or spectral conclusions occur in this condition. -/
def GaussianLayers (hm : 1 < m) (v : Parameters m c) (θ : Oscillator.Threshold) : Prop :=
  ∃ α B δ D : ℝ, Weak.small fun x =>
    ∀ (hx : 0 < x) {N : ℕ} [NeZero N] (_ : Size N), (m:ℝ)^2*Weak.R x^2 ≤ N →
      ∀ (g : Weak.Split m hm N x) {j : ℕ}
        (a : ScheduledRun g (θ.periods (c*g.b/x)) (firstPitch m N) j)
        (b : ScheduledRun g (2*θ.periods (c*g.b/x)) (firstPitch m N) j),
        Nonempty (ScheduledRun.GaussianPair a b v hx α B δ D)

theorem GaussianLayers.thermal {v : Parameters m c} {p : Weak.Constants m θ c}
    (gauss : GaussianLayers hm v θ) (hs : 2*c ≤ 1)
    (deg : 32 ≤ p.chart.k) (price : ThermalCost.required v θ ≤ p.chart.C) :
    ThermalFibers hm v p J := by
  obtain ⟨α,B,δ,D,h⟩ := gauss
  refine ⟨α,B,δ,D,cellBudget m,cellBudget_nonneg m,?_⟩
  apply (h.and ((fine_grid m v.time).and (Weak.TerminalChart.ready p.chart))).mono
  rintro x _ lt ⟨f,grid,t⟩ hx N _ d size g hδ w
  obtain ⟨u⟩ := f hx d size g w.first w.second
  let : NeZero g.L := ⟨g.pos.ne'⟩
  let : NeZero (θ.periods (c*g.b/x)) := ⟨w.first.plan.l_pos.ne'⟩
  let : NeZero (2*θ.periods (c*g.b/x)) := ⟨w.second.plan.l_pos.ne'⟩
  exact w.fibers_of_gaussian t lt.le hs ((ThermalCost.maxwell_le v θ).trans price)
    (w.brief.halfWords p.chart hx lt.le grid (by omega) deg price)
    (w.extended.halfWords p.chart hx lt.le grid le_rfl deg price) u

/-- The choice of chart parameters and the two Haar disintegrations are
internal to this reduction. The cutoff on the time scale is independent of N. -/
theorem path_of_gaussian {v : Parameters m c} (gauss : GaussianLayers hm v θ)
    (hs : 2*c ≤ 1) {X : ℝ} (hX : 0 < X) :
    ∃ γ, PathBound hm X γ ∧ γ ≤ sInf (pinned hm X) ∧ γ ≤ sInf (unpinning hm X) := by
  obtain ⟨p,J,b,l,s⟩ := thermal_parameters hm v θ 32 (ThermalCost.required v θ)
  exact thermal_path s (gauss.thermal hs b l) X hX

end KSVacuum.Physical
