import KSVacuum.SliceSupport

/-!
# A continuous extension by zero, including its directional derivatives
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
set_option maxHeartbeats 150000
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

def liftValue (hn : 0 < N) (d : ℝ) (f : Residual N → ℂ) :=
  (region hn d).indicator (fun V => f (coord hn V))

def liftDrift (hn : 0 < N) (d : ℝ) (f : Residual N → ℂ) (i : Generator N) :=
  (region hn d).indicator (fun V => fderiv ℝ f (coord hn V) (motion hn V i))

theorem unfit (hu : ¬ fitted hn s U) (hv : U ∈ region hn d) :
    2*s < ‖(coordinates hn).symm (coord hn U)‖ :=
  lt_of_not_ge fun e => hu ⟨coord hn U,(coord_recover hv).symm,e⟩

include b in
theorem value_off (hu : ¬ fitted hn s U) : liftValue hn d f U = 0 := by
  by_cases p : U ∈ region hn d
  · rw [liftValue,indicator_of_mem p,b.away _ (unfit hu p)]
  exact indicator_of_notMem p _

include b in
theorem drift_off (i : Generator N) (hu : ¬ fitted hn s U) : liftDrift hn d f i U = 0 := by
  by_cases p : U ∈ region hn d
  · rw [liftDrift,indicator_of_mem p,b.deriv_zero (unfit hu p)]
    rfl
  exact indicator_of_notMem p _

include a in
theorem lift_continuous {W : Config N → ℂ} (c : Continuous W)
    (h : ∀ V, ¬ fitted hn s V → V ∈ region hn d → W V = 0) :
    Continuous ((region hn d).indicator W) := by
  apply continuous_iff_continuousAt.mpr
  intro V
  by_cases p : V ∈ region hn d
  · refine c.continuousAt.congr ?_
    filter_upwards [(region_open hn d).mem_nhds p] with x hx
    rw [indicator_of_mem hx]
  have k : V ∈ {U | fitted hn s U}ᶜ := fun t => p (a.within t)
  refine (continuousAt_const (y := (0:ℂ))).congr ?_
  filter_upwards [(fitted_closed hn s).isOpen_compl.mem_nhds k] with x hx
  by_cases q : x ∈ region hn d
  · rw [indicator_of_mem q,h x hx q]
  rw [indicator_of_notMem q]

def Room.extend (a : Room hn hm d K C s) (b : Local hn s f) : Functions N :=
  ⟨liftValue hn d f, lift_continuous a (b.smooth.continuous.comp (coord_cont hn))
    (fun _ h p => b.away _ (unfit h p))⟩

def Room.direction (a : Room hn hm d K C s) (b : Local hn s f) (i : Generator N) : Functions N :=
  ⟨liftDrift hn d f i, lift_continuous a
    (((b.smooth.continuous_fderiv (by norm_num)).comp (coord_cont hn)).clm_apply (motion_cont hn i))
    (fun _ h p => by simp [b.deriv_zero (unfit h p)])⟩

theorem Room.extend_eq (hv : U ∈ region hn d) : a.extend b U = f (coord hn U) :=
  indicator_of_mem hv (fun V => f (coord hn V))

theorem Room.direction_eq (i : Generator N) (hv : U ∈ region hn d) :
    a.direction b i U = fderiv ℝ f (coord hn U) (motion hn U i) :=
  indicator_of_mem hv (fun V => fderiv ℝ f (coord hn V) (motion hn V i))

end KSVacuum.Physical.Slice
