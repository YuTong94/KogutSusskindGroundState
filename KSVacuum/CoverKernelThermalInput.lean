import KSVacuum.CoverKernelThermalPair
import KSVacuum.CoverKernelFineFamily

/-!
# Uniform weak input retaining the actual terminal matrices and histories
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Slices

open Physical Mesh TreeChart TreeChart.Series TreeChart.RegularAction
open Uneven.Slab.Elliptic Uneven.Slab

open TimeRing Mesh.RunPlan ScheduledRun Mesh.MicroSlice

variable {m : ℕ} (hm : 1 < m) {θ : Oscillator.Threshold} {c : ℝ}
  (v : Mesh.MicroSlice.Parameters m c) (p : Weak.Constants m θ c) {J : ℝ}

/-- Existence of one actual pair, with no selection of a replacement
abstract experiment before the two terminal comparisons have been made. -/
def ThermalAt (hm : 1 < m) (v : Mesh.MicroSlice.Parameters m c) (p : Weak.Constants m θ c) (J x : ℝ) : Prop :=
  ∀ (hx : 0 < x) {N : ℕ} [NeZero N] (d : Size N), (m:ℝ)^2*Weak.R x^2 ≤ N →
    ∃ (g : Weak.Split m hm N x) (hδ : 0 < c*g.b/x), Nonempty (ThermalPair v d p g hx hδ J)

structure ThermalInput (hm : 1 < m) (v : Mesh.MicroSlice.Parameters m c) (p : Weak.Constants m θ c)
    (J : ℝ) : Prop where
  count : 3*p.chart.C ≤ p.D
  large : 2 ≤ p.K
  nonnegative : 0 ≤ J
  estimates : Weak.small (ThermalAt hm v p J)

attribute [local irreducible] manyRate standardWindows

theorem thermal_uniform
    (q : Pays p (manyRate (standardWindows m (Nat.zero_lt_of_lt hm)) 200 1 c (scale c) / 2 / 2))
    (j₀ : perBond m (Nat.zero_lt_of_lt hm) v.α v.A (scale c) v.β 1 v.H ≤ J) :
    Weak.small (ThermalAt hm v p J) := by
  have h := v.large
  have t := Weak.split_exists hm (by omega) p.params
  have z := (v.plans 200 le_rfl 1 zero_lt_one (lowerLength c) (upperLength θ c)
    (lowerLength_pos v.time) (upperLength_pos θ c).le).2
  apply ((z.and (fine_room m)).and ((clockRoom_small v.time).and t)).mono
  rintro x _ _ ⟨⟨r,f⟩,a,u⟩ hx N _ d size
  obtain ⟨g⟩ := u size
  have hδ := div_pos (mul_pos v.time g.grid.cut.pos) hx
  exact ⟨g,hδ,thermal_pair v d hx hδ p r f a q j₀ size⟩

theorem thermal_input (chart : Weak.ChartScale m) (b : Weak.SizeBounds chart θ c) :
    ∃ (p : Weak.Constants m θ c) (J : ℝ), p.chart = chart ∧ ThermalInput hm v p J := by
  let f := Nat.zero_lt_of_lt hm
  have k : 0 < manyRate (standardWindows m f) 200 1 c (scale c) / 2 / 2 :=
    half_pos (half_pos (manyRate_pos (standardWindows m f) 200 zero_lt_one v.time v.rate.positive))
  obtain ⟨p,cp,hD,hK,m₀⟩ := constants chart b k
  let J := perBond m f v.α v.A (scale c) v.β 1 v.H
  exact ⟨p,max 0 J,cp,hD,hK,le_max_left ..,thermal_uniform hm v p m₀ (le_max_right ..)⟩

theorem thermal_parameters (θ : Oscillator.Threshold) (d : ℕ) (Z : ℝ) :
    ∃ (p : Weak.Constants m θ c) (J : ℝ), d ≤ p.chart.k ∧ Z ≤ p.chart.C ∧
      ThermalInput hm v p J := by
  obtain ⟨chart,b,s,g⟩ := scales (Nat.zero_lt_of_lt hm) θ v.time d Z
  obtain ⟨p,J,r,a⟩ := thermal_input hm v chart b
  exact ⟨p,J,r.symm ▸ s,r.symm ▸ g,a⟩

end KSVacuum.Haar.Forest.Rect.Slices
