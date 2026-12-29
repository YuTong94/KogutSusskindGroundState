import KSVacuum.ExponentialDensityParameters

/-!
# Jacobian columns of the Hopf cube in ambient quaternion coordinates
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory
open scoped RealInnerProductSpace ContDiff Quaternion Classical
namespace KSVacuum.Atlas.ExponentialDensity

open Set Real
open scoped Haar unitInterval
variable (p : Parameters) (x y : Color)

def assembled (x : Color) :=
   (√(x 0) * cos (2*π*x 1)) • (1 : Q) +
   (√(x 0) * sin (2*π*x 1)) • axisQ 0 +
   (√(1-x 0) * cos (2*π*x 2)) • axisQ 1 +
   (√(1-x 0) * sin (2*π*x 2)) • axisQ 2

theorem assemble_eq : ambient = assembled := by
  funext x
  ext <;> simp [assembled,ambient,axisQ]

theorem ambient_smooth :
    ContDiffAt ℝ ω ambient center := by
  rw [assemble_eq]
  have u : ContDiffAt ℝ ω (fun z : Color => √(z 0)) center :=
    (show ContDiffAt ℝ ω (fun z : Color => z 0) center by fun_prop).sqrt
      (by norm_num [center])
  have w : ContDiffAt ℝ ω (fun z : Color => √(1-z 0)) center :=
    (show ContDiffAt ℝ ω (fun z : Color => 1-z 0) center by fun_prop).sqrt
      (by norm_num [center])
  unfold assembled
  fun_prop

theorem ambient_rate : fderiv ℝ ambient center x =
    ⟨-r*x 0,-(2*π*r)*x 1,r*x 0,-(2*π*r)*x 2⟩ := by
  have d₀ := (first_radius.mul (cos_phase 1)).smul_const (1:Q)
  have d₁ := (first_radius.mul (sin_phase 1)).smul_const (axisQ 0)
  have d₂ := (second_radius.mul (cos_phase 2)).smul_const (axisQ 1)
  have d₃ := (second_radius.mul (sin_phase 2)).smul_const (axisQ 2)
  have h := ((d₀.add d₁).add d₂).add d₃
  have e := h.fderiv
  change fderiv ℝ assembled center = _ at e
  rw [assemble_eq,e]
  simp only [center,show (1:ℝ)-1/2 = 1/2 by norm_num,show 2*π*(1/2)=π by ring,
    sin_pi,cos_pi]
  ext <;> simp [axisQ,slot_apply,r] <;> ring

end KSVacuum.Atlas.ExponentialDensity
