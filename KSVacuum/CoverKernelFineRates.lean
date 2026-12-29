import KSVacuum.CoverKernelFineSingle
import KSVacuum.CoverKernelFineBox

/-!
# A common choice of volume and action constants for the two clocks
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing Physical Mesh Mesh.RunPlan
open Uneven.Slab.Elliptic Uneven.Slab
open scoped ENNReal

namespace ScheduledRun
variable {m : ℕ} {c : ℝ} {θ : Oscillator.Threshold}

def sitePrice (θ : Oscillator.Threshold) (m : ℕ) (c κ : ℝ) :=
  faceLossPrice (κ/2) * (2*(θ.T+1)*m^3/c)

structure Pays (p : Weak.Constants m θ c) (κ : ℝ) : Prop where
  exponent : p.a ≤ κ/2
  volume : sitePrice θ m c κ ≤ p.A

theorem constants (chart : Weak.ChartScale m) (e : Weak.SizeBounds chart θ c)
    {κ : ℝ} (k : 0 < κ) :
    ∃ p : Weak.Constants m θ c, p.chart = chart ∧ 3*p.chart.C ≤ p.D ∧
      2 ≤ p.K ∧ Pays p κ := by
  have q := chart.positive
  exact ⟨⟨chart,e,3*chart.C,2,max 0 (sitePrice θ m c κ),κ/2,
    by positivity,by norm_num,le_max_left ..,half_pos k⟩,rfl,le_rfl,le_rfl,le_rfl,le_max_right ..⟩

theorem scales (hm : 0 < m) (θ : Oscillator.Threshold) (hc : 0 < c) (d : ℕ) (B : ℝ) :
    ∃ chart : Weak.ChartScale m, Weak.SizeBounds chart θ c ∧
      d ≤ chart.k ∧ B ≤ chart.C := by
  let C := max (max 1 B) (max (4*π*(m:ℝ)^4)
    (max (4/(c/m)) (max (2*(θ.T+1)) (2*(θ.T+1)*m^3/c))))
  have p : 0 < C := zero_lt_one.trans_le ((le_max_left ..).trans (le_max_left ..))
  have q : 4*π*(m:ℝ)^4 ≤ C := (le_max_left ..).trans (le_max_right ..)
  refine ⟨⟨C,max d 8,p,q,le_max_right ..⟩,⟨?_,?_,?_⟩,le_max_left ..,
    (le_max_right ..).trans (le_max_left ..)⟩
  · exact (div_le_iff₀ (by positivity : 0 < c/m)).mp
      ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)))
  · exact (le_max_left ..).trans ((le_max_right ..).trans
      ((le_max_right ..).trans (le_max_right ..)))
  exact (le_max_right ..).trans ((le_max_right ..).trans
    ((le_max_right ..).trans (le_max_right ..)))

end ScheduledRun

end KSVacuum.Haar.Forest.Rect.Slices
