import KSVacuum.MicroTransportSlab

/-!
# Continuity at zero time jointly in the endpoints and time
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset
open Haar

variable {X Y : State N M} {s r : ℝ}
variable {x : Input N M} {f g : Source N M}

omit [NeZero N] [NeZero M] in
theorem actual_continuous : Continuous (@actual N M) :=
  continuous_pi fun i => (show Continuous reprQ from continuous_subtypeVal).comp
    (continuous_apply i)

abbrev SpaceTime (N M : ℕ) := ℝ × State N M × State N M

def sample (z : SpaceTime N M) := stateData z.2.1 z.2.2 z.1

omit [NeZero N] [NeZero M] in
theorem sample_continuous : Continuous (@sample N M) := by
  have a : Continuous (fun X : State N M => liftField (actual X)) :=
    liftField.continuous.comp actual_continuous
  have b : Continuous (fun s : ℝ => weights (uniform N M (s^2))) :=
    continuous_pi fun _ => Complex.continuous_ofReal.comp (continuous_id.pow 2)
  exact (a.comp (continuous_fst.comp continuous_snd)).prodMk
    ((a.comp (continuous_snd.comp continuous_snd)).prodMk (b.comp continuous_fst))

theorem profiles_continuous (h : Tube r s X Y) (j : ℕ) :
    ContinuousAt (Function.uncurry (profiles r X j)) (s,Y) := by
  have k : Continuous (fun z : ℝ × State N M => (z.1,actual z.2)) :=
    continuous_fst.prodMk (actual_continuous.comp continuous_snd)
  exact ((coeff_real r j).ambient h j).continuousAt.comp (x := (s,Y))
    (f := fun z : ℝ × State N M => (z.1,actual z.2)) k.continuousAt

theorem profiles_limit (u : Short r) (X : State N M) (j : ℕ) :
    Tendsto (Function.uncurry (profiles r X j)) (𝓝[>] 0 ×ˢ 𝓝 X) (𝓝 0) := by
  have k := (profiles_continuous (diagonal_tube u X) j).tendsto
  rw [Function.uncurry_apply_pair,profiles_origin u,nhds_prod_eq] at k
  exact k.mono_left (Filter.prod_mono nhdsWithin_le_nhds le_rfl)

end KSVacuum.Physical.MicroEuler
