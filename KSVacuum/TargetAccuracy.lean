import KSVacuum.PhaseClose
import KSVacuum.FullRamps

/-!
# Comparing the actual target of a ramp to the uncut vacuum

The target is a fixed choice of ground vector in the physical band,
included in the unrestricted band. The phase accounts for all choices
of diagonalizations at the two endpoints.
-/

noncomputable section
open Module
namespace KSVacuum.Physical.Ramp
open Poly

variable {N m n : ℕ} {hn : 0 < N} {hm : 1 < m} {x u X a ν g : ℝ}
  {S : HeatSpectrum} {hd : 2 ≤ finrank ℂ (band hn .physical n)}

theorem target_close (hN : 2 ≤ N) (h : 1 ≤ n)
    (ha : 0 < a) (hx : a ≤ x) (hx' : x ≤ X) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hg : 0 < g) (hν : 0 < ν)
    (hJ : budget N a + 3*X/2 ≤ threshold N a ((n:ℝ)/2) (compressionError g ν))
    (d : Diagonal hn hm .physical x u S) (hs : g ≤ gap hn hm x u) :
    PhaseClose (d.v 0).val (target hn hm hd x u).val ν := by
  rw [gap_eq hn hm d] at hs
  let U := embed hn .physical n
  have hζ : 0 < compressionError g ν := by unfold compressionError; positivity
  have cmp := (spin_bound hn .physical n).low_levels (trials hn hN h).low hd ha hx hx'
    hu hu' hζ hJ d
  let q := (compressed_levels U hm x u hd).choose
  have e : q.form = energy U hm x u := (compressed_levels U hm x u hd).choose_spec.1
  obtain ⟨c,hc,hb⟩ := compression_angle (h := d.discrete) (k := q) rfl e hg hs cmp.upper
  refine ⟨c,hc,?_⟩
  change ‖c • d.discrete.ground - U q.ground‖ ≤ ν
  apply le_of_sq_le_sq (hb.trans _) hν.le
  rw [compressionError]
  field_simp
  nlinarith [sq_nonneg ν]

theorem seed_close (d : Diagonal hn hm .physical a 1 S) {e : ℝ}
    {w : band hn .full n}
    (hw : PhaseClose w.val (d.v 0).val e)
    (hv : PhaseClose (d.v 0).val (target hn hm hd a 1).val ν) :
    PhaseClose w (target hn hm hd a 1) (e+ν) := by
  exact PhaseClose.reflect (U := (band hn .full n).subtypeₗᵢ) (hw.trans hv)

theorem output_close (d : Diagonal hn hm .physical X 0 S)
    (hv : PhaseClose (d.v 0).val (target hn hm hd X 0).val ν)
    {z : band hn .full n} (hz : ‖z‖ = 1) {δ : ℝ}
    (he : pureDistance (target hn hm hd X 0) z ≤ δ) :
    pureDistance (d.v 0).val z.val ≤ ν + 2*δ := by
  have k := PhaseClose.of_pure (target_unit hd hm X 0) hz he
  exact (hv.trans (k.map (band hn .full n).subtypeₗᵢ)).pure d.discrete.unit hz

end KSVacuum.Physical.Ramp
