import KSVacuum.WeakTerminalFields
import KSVacuum.HaarLinkChart

/-!
# The omitted antipode is null for every finite product of free Haar links
-/

noncomputable section
open Finset MeasureTheory Real
open scoped Quaternion Classical
namespace KSVacuum.Weak.TerminalChart

open Haar Physical Coordinates
variable {L n : ℕ} (hl : 0 < L) (hn : 0 < n)

open Atlas Metric
open scoped ENNReal

theorem singleton_null (g : GroupQ) : probability {g} = 0 := by
  obtain ⟨d,h⟩ := link_box
  have e : MeasurableSet ({g} : Set GroupQ) := measurableSet_singleton _
  have a := (h.translated g).measure_preimage e.nullMeasurableSet
  rw [Measure.restrict_apply e, Set.inter_eq_self_of_subset_left
    (Set.singleton_subset_iff.mpr (show g ∈ linkPatch d g by
      change g*g⁻¹ ∈ patch d
      rw [mul_inv_cancel]
      exact h.one_mem))] at a
  change linkHaar {g} = 0
  rw [← a, linkMeasure]
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply ((h.translated g).measurable e)]
  refine measure_mono_null (t := {0}) ?_ (measure_singleton _)
  rintro x ⟨hx,hy⟩
  change rotate x * g = g at hx
  have u : rotate x = 1 := mul_right_cancel (hx.trans (one_mul g).symm)
  have v := h.inverse x (mem_ball_zero_iff.mp hy)
  rw [u] at v
  simpa using v.symm

theorem antipode {u : GroupQ} (a : ¬ roundDistance (reprQ u) < 2*π) :
    reprQ u = -1 := by
  have t := abs_real_inner_le_norm (reprQ u) (1:ℍ)
  rw [Quaternion.inner_def,star_one,mul_one,repr_unit,norm_one,one_mul,abs_le] at t
  have e : (reprQ u).re ≤ -1 := le_of_not_gt fun h =>
    a (mul_lt_mul_of_pos_left (arccos_lt_pi.mpr h) zero_lt_two)
  have b := im_norm (repr_unit u)
  rw [arccos_eq_pi.mpr e,sin_pi,norm_eq_zero] at b
  have q := Quaternion.re_add_im (reprQ u)
  rw [b,add_zero,e.antisymm t.1] at q
  simpa using q.symm

theorem principal_ae : ∀ᵐ u ∂probability, roundDistance (reprQ u) < 2*π := by
  rw [ae_iff]
  by_cases h : ∃ u : GroupQ, ¬roundDistance (reprQ u) < 2*π
  · obtain ⟨u,hu⟩ := h
    exact measure_mono_null (fun v hv => Set.mem_singleton_iff.mpr
      (Subtype.ext ((antipode hv).trans (antipode hu).symm))) (singleton_null u)
  exact measure_mono_null (fun v hv => (h ⟨v,hv⟩).elim) (measure_empty (μ := probability))

end KSVacuum.Weak.TerminalChart
