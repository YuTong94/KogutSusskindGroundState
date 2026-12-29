import KSVacuum.MicroHeatGenerator
import KSVacuum.MicroHeatLocalized
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Uniform small-time expansion of a heat average on compact test families
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

theorem LinkSmooth.heat_increment {f : GroupQ → ℝ} (h : LinkSmooth f)
    (p : GroupQ) {t : ℝ} (ht : 0 < t) :
    ∃ s ∈ Set.Ioo 0 t,
      heatAverage t p f - f p = t * heatAverage s p (fun q => lapOne f q / 2) := by
  obtain ⟨s,hs,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope'
    (fun u => heatAverage u p f) (fun u => heatAverage u p (fun q => lapOne f q / 2)) ht
    (fun u => u) (fun _ => 1) (fun _ hu => h.heat_derivative p hu.1)
    (fun x _ => hasDerivAt_id' x) (heatAverage_tendsto h.continuous p)
    (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ))))
    (h.heat_derivative p ht).continuousAt.continuousWithinAt
    (tendsto_id.mono_left (nhdsWithin_le_nhds (a := t)))
  rw [sub_zero,mul_one] at e
  exact ⟨s,hs,e.symm⟩

variable {A : Type} [PseudoMetricSpace A] [CompactSpace A] {f : A → GroupQ → ℝ}

theorem heat_expansion (h : ∀ u, LinkSmooth (f u))
    (l : Continuous (Function.uncurry (fun u => lapOne (f u))))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u p,
      |heatAverage t p (f u) - f u p - t*(lapOne (f u) p/2)| ≤ t*ε := by
  have k : Continuous (Function.uncurry (fun u q => lapOne (f u) q / 2)) := l.div_const 2
  obtain ⟨r,hr,w⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp
    (oneLink_concentrates.uniform k hε)
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  intro u p
  obtain ⟨s,hs,e⟩ := (h u).heat_increment p ht.1
  rw [e,← mul_sub,abs_mul,abs_of_pos ht.1]
  exact mul_le_mul_of_nonneg_left (w (show s ∈ Set.Ioo 0 r from
    ⟨hs.1,hs.2.trans ht.2⟩) u p) ht.1.le

end KSVacuum.Physical.PW.Micro
