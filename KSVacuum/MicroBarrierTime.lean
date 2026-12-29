import KSVacuum.MicroHeatConcentration
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Uniform first-order time increments on a compact positive slab
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

variable {E : Type} [PseudoMetricSpace E] [CompactSpace E]
  {U W : ℝ → E → ℝ} {l r ε : ℝ}

def restrictTime (l r : ℝ) (U : ℝ → E → ℝ) (s : Set.Icc l r) := U s

def Joint (l r : ℝ) (U : ℝ → E → ℝ) :=
  Continuous (Function.uncurry (restrictTime l r U))

omit [CompactSpace E] in
theorem Joint.at_time (h : Joint l r U) {s : ℝ} (hs : s ∈ Set.Icc l r) : Continuous (U s) := by
  unfold Joint at h
  exact h.comp (show Continuous (fun X : E => ((⟨s,hs⟩ : Set.Icc l r),X)) from
    continuous_const.prodMk continuous_id)

theorem time_increment {D : Set E} (w : Joint l r W)
    (dt : ∀ X ∈ D, ∀ s ∈ Set.Icc l r, HasDerivAt (fun z => U z X) (W s X) s)
    (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s, l ≤ s → s+t ≤ r → ∀ X ∈ D,
      U (s+t) X ≤ U s X + t * (W s X + ε) := by
  obtain ⟨δ,d,m⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous w) ε hε
  filter_upwards [Ioo_mem_nhdsGT d] with t ht
  intro s hs hsr X hx
  have h : s < s+t := lt_add_of_pos_right _ ht.1
  have inside : Set.Icc s (s+t) ⊆ Set.Icc l r := Set.Icc_subset_Icc hs hsr
  obtain ⟨u,hu,b⟩ := exists_hasDerivAt_eq_slope (fun z => U z X) (fun z => W z X) h
    (fun z hz => (dt X hx z (inside hz)).continuousAt.continuousWithinAt)
    (fun z hz => dt X hx z (inside (Set.Ioo_subset_Icc_self hz)))
  have h₁ : u ∈ Set.Icc l r := inside (Set.Ioo_subset_Icc_self hu)
  have h₂ : s ∈ Set.Icc l r := ⟨hs,h.le.trans hsr⟩
  have k : dist ((⟨u,h₁⟩ : Set.Icc l r),X) ((⟨s,h₂⟩ : Set.Icc l r),X) < δ := by
    rw [Prod.dist_eq,dist_self,max_lt_iff,Subtype.dist_eq,Real.dist_eq]
    refine ⟨?_,d⟩
    change |u-s| < δ
    rw [abs_of_pos (sub_pos.mpr hu.1)]
    linarith only [hu.2,ht.2]
  have y := m k
  change dist (W u X) (W s X) < ε at y
  rw [Real.dist_eq] at y
  rw [add_sub_cancel_left,eq_div_iff ht.1.ne'] at b
  linarith only [b,mul_lt_mul_of_pos_left (abs_lt.mp y).2 ht.1]

end Barrier

end KSVacuum.Physical.PW.Micro
