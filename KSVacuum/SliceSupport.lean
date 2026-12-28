import KSVacuum.MotionContinuity

/-!
# Support inside the product chart
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
set_option maxHeartbeats 100000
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

def region (hn : 0 < N) (d : ℝ) : Set (Config N) := Haar.fix hn ⁻¹' chart d N

theorem region_open (hn : 0 < N) (d : ℝ) : IsOpen (region hn d) := by
  apply IsOpen.preimage (fix_cont hn)
  exact isOpen_set_pi Set.finite_univ fun _ _ => open_patch d

theorem continuous_array : Continuous (expArray (N := N)) :=
  continuous_pi fun e => continuous_rotate.comp (gather e).continuous

theorem array_mem (h : LinkBox d) (hz : z ∈ Atlas.domain d N) : expArray z ∈ chart d N :=
  fun e _ => h.mem_patch (domain_iff.mp hz e)

variable {U : Config N}

theorem coord_domain (h : U ∈ region hn d) : coord hn U ∈ Atlas.domain d N :=
  domain_iff.mpr fun e => (h e (Set.mem_univ _)).2

theorem coord_recover (h : U ∈ region hn d) : expArray (coord hn U) = Haar.fix hn U :=
  by
    funext e
    have p : Haar.fix hn U e ∈ patch d := h e (Set.mem_univ e)
    change rotate (Atlas.angle (Haar.fix hn U e)) = Haar.fix hn U e
    exact rotate_angle (p := Haar.fix hn U e) p.1

theorem fitted_closed (hn : 0 < N) (s : ℝ) : IsClosed {U | fitted hn s U} := by
  let B := closedBall (0 : Oscillator.Space N) (2*s)
  have p : IsCompact B := isCompact_closedBall _ _
  have q : IsCompact (expArray '' (coordinates hn '' B)) :=
    (p.image (coordinates hn).continuous_of_finiteDimensional).image continuous_array
  have e : {U | fitted hn s U} = Haar.fix hn ⁻¹' (expArray '' (coordinates hn '' B)) := by
    ext V
    constructor
    · rintro ⟨y,hv,hy⟩
      exact ⟨y,⟨_,mem_closedBall_zero_iff.mpr hy,(coordinates hn).apply_symm_apply _⟩,hv.symm⟩
    · rintro ⟨_,⟨w,hw,rfl⟩,e⟩
      exact ⟨_,e.symm,by rw [LinearEquiv.symm_apply_apply]; exact mem_closedBall_zero_iff.mp hw⟩
  rw [e]
  exact q.isClosed.preimage (fix_cont hn)

structure Local (hn : 0 < N) (s : ℝ) (f : Residual N → ℂ) : Prop where
  smooth : ContDiff ℝ 1 f
  away : ∀ z, 2*s < ‖(coordinates hn).symm z‖ → f z = 0

variable {f : Residual N → ℂ}
theorem Local.zero (b : Local hn s f) (hz : 2*s < ‖(coordinates hn).symm z‖) :
    f =ᶠ[𝓝 z] fun _ => 0 := by
  have c : Continuous (fun y => ‖(coordinates hn).symm y‖) :=
    (coordinates hn).symm.continuous_of_finiteDimensional.norm
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds hz)] with y hy
  exact b.away _ hy

theorem Local.compact (b : Local hn s f) : HasCompactSupport f := by
  apply HasCompactSupport.intro (isCompact_closedBall 0 (8*(N:ℝ)^2*(2*s)))
  intro y hy
  rw [mem_closedBall_zero_iff] at hy
  exact b.away y (lt_of_not_ge fun h => hy ((radius_estimate hn y).trans
    (mul_le_mul_of_nonneg_left h (by positivity))))

theorem Local.deriv_zero (b : Local hn s f) (hz : 2*s < ‖(coordinates hn).symm z‖) :
    fderiv ℝ f z = 0 := by rw [(b.zero hz).fderiv_eq,fderiv_const_apply]

theorem Room.within (a : Room hn hm d K C s) (b : fitted hn s U) : U ∈ region hn d := by
  obtain ⟨y,hy,h⟩ := b
  exact (show Haar.fix hn U ∈ chart d N by rw [hy]; exact array_mem a.fixed.box (a.local_domain h))

end KSVacuum.Physical.Slice
