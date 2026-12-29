import KSVacuum.EllipticTimedRows

/-!
# Rescaling the parent interpolant on one child time interval
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate
variable {k N r l : ℕ} [NeZero N] {Q U : Slice N} {c t R : ℝ} {i : Fin 3}

structure Segment (k r : ℕ) (c : ℝ) (Q U : Slice N) where
  start : ℝ
  width : ℝ
  level : Level k r width

namespace Segment
variable (B : Segment k r c Q U)

def clock (t : ℝ) := B.start + B.width * t

omit [NeZero N] in
theorem time_deriv (t : ℝ) : HasDerivAt B.clock B.width t := by
  have d := ((hasDerivAt_id' t).const_mul B.width).const_add B.start
  rw [mul_one] at d
  exact d

omit [NeZero N] in
theorem time_cont : Continuous B.clock :=
  continuous_iff_continuousAt.mpr fun t => (B.time_deriv t).continuousAt

omit [NeZero N] in
theorem time_zero : B.clock 0 = B.start := by simp [clock]
omit [NeZero N] in
theorem time_one : B.clock 1 = B.start + B.width := by simp [clock]

def X (t : ℝ) := path k c (B.clock t) Q U
def V (t : ℝ) := (B.width:ℂ) • drift k c (B.clock t) Q U

def E (i : Fin 3) (t : ℝ) := slabVelocity k c (B.clock t) i Q U
def M (t : ℝ) := magnetic k c (B.clock t) Q U

theorem X_deriv (t : ℝ) : HasDerivAt B.X (B.V t) t := by
  rw [V,Complex.coe_smul]
  exact (path_deriv k c (B.clock t) Q U).scomp t (B.time_deriv t)

theorem X_ac : AbsolutelyContinuousOnInterval B.X 0 1 := by
  apply ac_of_derivative B.X_deriv
  have d : Continuous (fun s => drift k c s Q U) :=
    continuous_iff_continuousAt.mpr fun t => (drift_deriv k c t Q U).continuousAt
  exact (continuous_const (y := (B.width:ℂ))).smul (d.comp B.time_cont)

theorem E_deriv (i : Fin 3) (t : ℝ) :
    HasDerivAt (B.E i) ((B.width:ℂ) • (((c^2:ℝ):ℂ) • rotate k i N (B.M t))) t := by
  rw [Complex.coe_smul]
  exact (slabVelocity_deriv k c (B.clock t) i Q U).scomp t (B.time_deriv t)

theorem E_ac (i : Fin 3) : AbsolutelyContinuousOnInterval (B.E i) 0 1 :=
  ac_of_derivative (B.E_deriv i)
    ((continuous_const (y := (B.width:ℂ))).smul ((continuous_const (y := ((c^2:ℝ):ℂ))).smul
      ((rotate k i N).continuous_of_finiteDimensional.comp
        ((magnetic_continuous k c Q U).comp B.time_cont))))

theorem E_eq (i : Fin 3) (t : ℝ) :
    component i N (B.V t) - difference r i N (component 2 N Q.field) =
      (B.width:ℂ) • B.E i t := by
  rw [V,map_smul,B.level.difference,← smul_sub,path_velocity,E]

theorem M_eq (t : ℝ) : magneticCurl r N (B.X t) = (B.width:ℂ) • B.M t := by
  rw [X,B.level.curl,path_curl,M]

end Segment

end KSVacuum.Uneven.Slab.Elliptic
