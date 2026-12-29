import KSVacuum.MicroHeatVariable
import KSVacuum.MicroHeatDyadicBound
import Mathlib.Analysis.Calculus.DSlope

/-!
# First variation of the two magnetic half weights
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Quadrature.Hopf

variable {J : Type} {a t : ℝ} {V : LinkField J → ℝ}

def magneticSlope (t x : ℝ) := x * dslope exp 0 (t*x)

@[simp] theorem magneticSlope_zero (x : ℝ) : magneticSlope 0 x = x := by
  simp [magneticSlope,dslope_same,(Real.hasDerivAt_exp 0).deriv]

theorem magneticSlope_identity (t x : ℝ) :
    exp (t*x) = 1 + t*magneticSlope t x := by
  have h := sub_smul_dslope exp 0 (t*x)
  rw [sub_zero,smul_eq_mul,exp_zero] at h
  unfold magneticSlope
  linarith

@[fun_prop] theorem exp_dslope : Continuous (dslope exp (0:ℝ)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases eq_or_ne x 0 with rfl | h
  · exact continuousAt_dslope_same.mpr (Real.hasDerivAt_exp 0).differentiableAt
  exact (continuousAt_dslope_of_ne h).mpr continuous_exp.continuousAt

theorem magneticSlope_continuous {X : Type} [TopologicalSpace X] {f g : X → ℝ}
    (c : Continuous f) (d : Continuous g) :
    Continuous (fun x => magneticSlope (f x) (g x)) :=
  d.mul (exp_dslope.comp (c.mul d))

def kick (a t : ℝ) (V F : LinkField J → ℝ) (X Y : LinkField J) :=
  magneticSlope t (-(V X+V Y)/(2*a)) * F Y

theorem kick_zero (a : ℝ) (V F : LinkField J → ℝ) (X : LinkField J) :
    kick a 0 V F X X = -(V X/a)*F X := by
  rw [kick,magneticSlope_zero]
  ring

theorem kick_continuous (v : Continuous V) {F : LinkField J → ℝ}
    (f : Continuous F) (X : LinkField J) : Continuous (kick a t V F X) :=
  (magneticSlope_continuous continuous_const ((continuous_const.add v).neg.div_const _)).mul f

variable [Fintype J]

theorem kick_action (ha : 0 < a) (ht : 0 < t) (v : Continuous V)
    {F : LinkField J → ℝ} (f : Continuous F) (X : LinkField J) :
    (∫ Y, magneticStep a t V X Y * F Y ∂lawField J) =
      (∫ Y, freeDensity (a*t) X Y * F Y ∂lawField J) +
        t * ∫ Y, freeDensity (a*t) X Y * kick a t V F X Y ∂lawField J := by
  have c := field_left (free_continuous (mul_pos ha ht)) X
  have d : Integrable (fun Y => freeDensity (a*t) X Y * F Y) (lawField J) :=
    int_compact (c.mul f)
  have k : Integrable (fun Y => t * (freeDensity (a*t) X Y * kick a t V F X Y))
      (lawField J) := int_compact (continuous_const.mul (c.mul (kick_continuous v f X)))
  rw [← integral_const_mul,← integral_add d k]
  refine integral_congr_ae (ae_of_all _ fun Y => ?_)
  change magneticStep a t V X Y * F Y =
    freeDensity (a*t) X Y * F Y + t * (freeDensity (a*t) X Y * kick a t V F X Y)
  rw [magneticStep,kick,mul_right_comm _ (freeDensity (a*t) X Y),← exp_add,
    show -(t/(2*a))*V X + -(t/(2*a))*V Y = t*(-(V X+V Y)/(2*a)) by ring,
    magneticSlope_identity]
  ring

end KSVacuum.Physical.PW.Micro
