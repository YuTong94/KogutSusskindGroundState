import KSVacuum.ChartIntegral

/-!
# Lifting a Lebesgue wave, with exact normalization
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
set_option maxHeartbeats 155000
open Haar Hodge Initialization Oscillator.Colour

variable {N m : ℕ} (hn : 0 < N) (g : Gauge N)

open Atlas MeasureTheory Set Metric Filter Topology
variable {d K C s t x : ℝ} {z : Residual N}

open Well
variable {hn : 0 < N} {hm : 1 < m}

variable (a : Room hn hm d K C s)
local notation "δ" => Well.delta C N s
local notation "χ" => Atlas.interior hn s
local notation "L₀" => Well.line hn hm

variable {f : Residual N → ℂ} (b : Local hn s f) {U : Config N}

open Tensor

theorem Local.int (b : Local hn s f) : Integrable (fun z => ‖f z‖^2) :=
  (b.smooth.continuous.memLp_of_hasCompactSupport b.compact).norm.integrable_sq

theorem Room.mul_local (a : Room hn hm d K C s) (b : Local hn s f)
    {r : Residual N → ℝ} (c : ∀ y ∈ Atlas.domain d N, ContDiffAt ℝ 1 r y) :
    Local hn s (r • f) := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,fun y hy => ?_⟩
  · intro y
    rcases le_or_gt ‖(coordinates hn).symm y‖ (2*s) with hy|hy
    · exact (c y (a.local_domain hy)).smul b.smooth.contDiffAt
    have e : r • f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [b.zero hy] with z hz
      rw [Pi.smul_apply',hz,smul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq e
  rw [Pi.smul_apply',b.away _ hy,smul_zero]

include a b in
theorem Room.dressed : Local hn s (weight (N := N) d • f) :=
  a.mul_local b fun _ => weight_smooth a.fixed.box

def Room.lift (a : Room hn hm d K C s) (b : Local hn s f) := a.trial (a.dressed b)

theorem Room.lift_val :
    (a.lift b).val =
      unfix hn (a.fixed.box.transport b.smooth.continuous.measurable b.int.integrableOn) := by
  apply Lp.ext
  have m := b.smooth.continuous.measurable
  have q := a.fixed.box.transport_ae m b.int.integrableOn
  apply (wave_value (a.extend (a.dressed b))).trans
  apply EventuallyEq.trans _ ((Lp.coeFn_compMeasurePreserving _ (tree_law hn)).trans
    ((tree_law hn).quasiMeasurePreserving.ae_eq_comp q)).symm
  exact ae_of_all _ fun V => by
    by_cases h : V ∈ region hn d
    · rw [a.extend_eq _ h,Pi.smul_apply',weight_eq a.fixed.box (coord_domain h),coord_recover h]
      exact (indicator_of_mem (show Haar.fix hn V ∈ Atlas.chart d N from h) (localWave d f)).symm
    exact (a.extend_away _ (fun u => h (a.within u))).trans
      (indicator_of_notMem (show Haar.fix hn V ∉ Atlas.chart d N from h) (localWave d f)).symm

theorem Room.lift_norm : ‖a.lift b‖^2 = ∫ y, ‖f y‖^2 := by
  change ‖(a.lift b).val‖^2 = _
  rw [a.lift_val b,(unfix hn).norm_map,a.fixed.box.transport_norm,← integral_indicator (domain_meas d N)]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    by_cases k : z ∈ Atlas.domain d N
    · exact indicator_of_mem k (fun z => ‖f z‖^2)
    simp [indicator_of_notMem k,b.away z (lt_of_not_ge fun e => k (a.local_domain e))]

end KSVacuum.Physical.Slice
