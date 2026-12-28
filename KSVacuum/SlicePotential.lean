import KSVacuum.TreeSection

/-!
# The barrier and the quadratic approximation in the integration chart
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
set_option maxHeartbeats 160000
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

theorem coordinate_section (z : Residual N) :
    field hn (sectionCfg z) =
      expLinks (Linear.treeMap hn (Oscillator.field hn ((coordinates hn).symm z))) 1 := by
  rw [field_section,← recover_tree]
  change expLinks _ _ = expLinks (unpack hn (coordinates hn ((coordinates hn).symm z))) _
  rw [LinearEquiv.apply_symm_apply]

theorem global_coordinates (U : Config N) :
    ∃ y, Haar.fix hn U = expArray y ∧
      Coordinate hn (field hn U) (Oscillator.field hn ((coordinates hn).symm y)) := by
  obtain ⟨A,p,_⟩ := exists_coordinate hn (unitary hn U) (periodic hn U)
  obtain ⟨v,rfl⟩ := Oscillator.field_all hn p.1 p.2.1 p.2.2.1
  refine ⟨coordinates hn v,?_,by rw [LinearEquiv.symm_apply_apply]; exact p⟩
  have e : field hn (sectionCfg (coordinates hn v)) = fixedLinks hn (field hn U) := by
    rw [coordinate_section,LinearEquiv.symm_apply_apply]
    exact p.reconstruction (unitary hn U)
  funext j
  apply Subtype.ext
  change reprQ (Haar.fix hn U j) = reprQ (expArray _ j)
  rw [fixed_at,← e,field_at,section_free]

include a in
theorem Room.chart (hz : ‖(coordinates hn).symm z‖ ≤ 2*s) :
    Coordinate hn (field hn (sectionCfg z)) (Oscillator.field hn ((coordinates hn).symm z)) := by
  rw [coordinate_section]
  refine (coordinate_chart hn (Oscillator.field_angular hn _) (Oscillator.field_periodic hn _)
    (Oscillator.field_orthogonal hn _) ?_).2.2
  rw [Oscillator.field_norm,sqrt_sq (norm_nonneg _)]
  have b := (a.simple 1 (by decide)).trans a.t_small
  rw [pow_one] at b
  linarith only [b,mul_le_mul_of_nonneg_left hz (by positivity : (0:ℝ) ≤ N),pi_gt_three]

include a in
theorem Room.potential (hf : Haar.fix hn U = expArray z)
    (hz : ‖(coordinates hn).symm z‖ ≤ 2*s) :
    |Well.P hm N s (field hn U) - Well.trap hn hm (s^4) z| ≤
      δ * Well.trap hn hm (s^4) z := by
  have e : Well.P hm N s (field hn U) = Well.P hm N s (field hn (sectionCfg z)) := by
    rw [← transform_section hn hf,potential_eq,potential_eq,mag_transform,pin_transform]
  rw [e]
  exact Well.inside hm a.large a.pos a.fixed.bound (a.chart hz)
    (unitary hn _) (by rw [Oscillator.field_norm,sqrt_sq (norm_nonneg _ )]; exact hz)

def cutoff (hn : 0 < N) (s d : ℝ) (U : Config N) :=
  (region hn d).indicator (fun V => Atlas.interior hn s (coord hn V)) U

theorem cutoff_range (U : Config N) : cutoff hn s d U ∈ Icc (0:ℝ) 1 := by
  unfold cutoff
  by_cases h : U ∈ region hn d
  · rw [indicator_of_mem h]
    exact interior_range _ _ _
  rw [indicator_of_notMem h]
  exact ⟨le_rfl,zero_le_one⟩

include a in
theorem Room.barrier (h : cutoff hn s d U ≠ 1) :
    Well.barrier N s ≤ Well.P hm N s (field hn U) := by
  obtain ⟨y,hy,k⟩ := global_coordinates (hn := hn) U
  apply Well.outside_P hm a.large a.pos k (unitary hn U) (periodic hn U)
  rw [Oscillator.field_norm]
  apply pow_le_pow_left₀ a.pos.le
  by_contra! e
  have q := a.pos
  have b := a.local_domain (y := y) (by linarith only [e,q])
  have t : U ∈ region hn d := a.within ⟨y,hy,by linarith only [e,q]⟩
  apply h
  rw [cutoff,indicator_of_mem t,coord,hy,a.fixed.box.log_exp b,Atlas.interior,
    tilt_inside hn q e.le,cos_zero]

end KSVacuum.Physical.Slice
