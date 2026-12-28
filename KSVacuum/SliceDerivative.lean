import KSVacuum.ExtendSlice

/-!
# The translated zero extension in the strong form domain
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
set_option maxHeartbeats 120000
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

variable (i : Generator N)

theorem Room.extend_away (h : ¬ fitted hn s U) : a.extend b U = 0 :=
  value_off (d := d) b h

theorem Room.direction_away (h : ¬ fitted hn s U) : a.direction b i U = 0 :=
  drift_off (d := d) b i h

theorem Room.pointwise (U : Config N) :
    HasDerivAt (fun t => a.extend b (shift hn i t U)) (a.direction b i U) 0 := by
  have k := (shift_cont hn i).comp (show Continuous (fun t : ℝ => (t,U)) by fun_prop)
  simp only [Function.comp_def] at k
  have u : Tendsto (fun t => shift hn i t U) (𝓝 0) (𝓝 U) := by
    simpa only [shift_zero] using k.tendsto 0
  by_cases p : U ∈ region hn d
  · rw [a.direction_eq b i p]
    have q := ((b.smooth.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0
      (motion_deriv hn U i))
    rw [shift_zero] at q
    apply q.congr_of_eventuallyEq
    filter_upwards [u.eventually ((region_open hn d).eventually_mem p)] with t ht
    exact a.extend_eq b ht
  have t : U ∈ {V | fitted hn s V}ᶜ := fun hu => p (a.within hu)
  rw [a.direction_away b i t]
  apply (hasDerivAt_const 0 (0:ℂ)).congr_of_eventuallyEq
  filter_upwards [u.eventually ((fitted_closed hn s).isOpen_compl.eventually_mem t)] with t ht
  exact a.extend_away b ht

theorem Room.strong_deriv :
    HasDerivAt (translate hn i (a.extend b)) (a.direction b i) 0 :=
  strong hn i (a.pointwise b i)

theorem Room.reg : Test.Reg hn i (a.extend b) := (a.strong_deriv b i).differentiableAt

theorem Room.d_eq : Test.D hn i (a.extend b) = a.direction b i :=
  (a.strong_deriv b i).deriv

def Room.trial (a : Room hn hm d K C s) (b : Local hn s f) : States hn .full :=
  ⟨wave N (a.extend b),fun i => (wave_derivative hn i (a.strong_deriv b i)).differentiableAt⟩

theorem Room.generator :
    partialD hn .full i (a.trial b) = wave N (a.direction b i) :=
  (wave_derivative hn i (a.strong_deriv b i)).deriv

end KSVacuum.Physical.Slice
