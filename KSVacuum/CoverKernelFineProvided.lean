import KSVacuum.CoverKernelFineUniform
import KSVacuum.CoverKernelRectPrepared

/-!
# Constructing the regular part of the weak input from the microscopic source bounds
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing Physical Mesh Mesh.RunPlan
open Uneven.Slab.Elliptic Uneven.Slab
open scoped ENNReal

open ScheduledRun PW.Micro PW.Micro.Barrier Mesh.MicroSlice

variable {m : ℕ} {r c B β R δ μ E ν D S W C : ℝ} {K : ℕ → ℕ → ℝ}
variable (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
  (w : MicroEuler.Slab r S c) (t : TimeWindow c W S physicalDrift)
  (e : 0 ≤ C) (coeff : UniformCoefficients r c S C) (h : RootBounds r c R δ μ E ν D K)
include hc sf r₀ small w t e coeff h

variable (hm : 1 < m) (large : 100 ≤ m)
  (q : WindowRatios (standardWindows m (Nat.zero_lt_of_lt hm)) B β)
include large q

attribute [local irreducible] manyRate standardWindows

theorem supplied {θ : Oscillator.Threshold} (chart : Weak.ChartScale m)
    (v : Weak.SizeBounds chart θ c) :
    ∃ (p : Weak.Constants m θ c) (J : ℝ),
      p.chart = chart ∧ Microscopic.PairedInput hm p J := by
  let f := Nat.zero_lt_of_lt hm
  obtain ⟨τ,P,H,L,α,A,_,ha,_,_,ready⟩ :=
    RectPlan.prepared hc sf r₀ small w t e coeff h f large q
  have b := (ready 200 le_rfl 1 zero_lt_one (lowerLength c) (upperLength θ c)
    (lowerLength_pos hc) (upperLength_pos θ c).le).2
  have k : 0 < manyRate (standardWindows m f) 200 1 c B / 2 / 2 := half_pos (half_pos
    (manyRate_pos (standardWindows m f) 200 zero_lt_one hc r₀.positive))
  obtain ⟨p,cp,hD,hK,m₀⟩ := constants chart v k
  let J := perBond m f α A B β 1 H
  refine ⟨p,max 0 J,cp,hc,hD,hK,le_max_left ..,?_⟩
  exact uniform_pairs hm hc sf r₀ small p b ha le_rfl zero_lt_one le_rfl m₀
    (le_max_right ..) large

theorem provided (θ : Oscillator.Threshold) (d : ℕ) (Z : ℝ) :
    ∃ (p : Weak.Constants m θ c) (J : ℝ), d ≤ p.chart.k ∧ Z ≤ p.chart.C ∧
      Microscopic.PairedInput hm p J := by
  obtain ⟨chart,v,s,g⟩ := scales (Nat.zero_lt_of_lt hm) θ hc d Z
  obtain ⟨p,J,r,a⟩ := supplied hc sf r₀ small w t e coeff h hm large q chart v
  exact ⟨p,J,r.symm ▸ s,r.symm ▸ g,a⟩

end KSVacuum.Haar.Forest.Rect.Slices
