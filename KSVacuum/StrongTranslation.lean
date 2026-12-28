import KSVacuum.DerivativeCost

/-!
# Uniform differentiability from a continuous pointwise generator

Integrate the translated candidate derivative in the continuous
function space and identify the primitive by point evaluations.
-/

noncomputable section
open Finset Real
open scoped Quaternion InnerProductSpace
namespace KSVacuum.Physical.Slice
open Haar Hodge Initialization Oscillator.Colour

variable {N m : ℕ} (hn : 0 < N) (g : Gauge N)

open MeasureTheory
variable (i : Generator N)

theorem shift_cont : Continuous (fun p : ℝ × Config N => shift hn i p.1 p.2) := by
  have c : Continuous (rotation hn i) := by
    apply continuous_pi
    intro e
    let v := (1/2:ℝ) • angularField hn (Pi.single i 1) (liftSite e.1) e.2
    have k : Continuous (fun t : ℝ => NormedSpace.exp (t • v)) :=
      continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const v t).continuousAt
    exact k.subtype_mk _
  exact (c.comp continuous_fst).mul continuous_snd

theorem translate_cont (f : Functions N) : Continuous (translate hn i f) := by
  let k : C(ℝ × Config N,ℂ) := ⟨_,f.continuous.comp (shift_cont hn i)⟩
  exact k.curry.continuous

theorem strong {f b : Functions N}
    (h : ∀ U, HasDerivAt (fun t => f (shift hn i t U)) (b U) 0) :
    HasDerivAt (translate hn i f) b 0 := by
  have d (U : Config N) (t : ℝ) :
      HasDerivAt (fun s => f (shift hn i s U)) (b (shift hn i t U)) t := by
    have u := HasDerivAt.comp_sub_const t t (show
      HasDerivAt (fun s => f (shift hn i s (shift hn i t U))) _ (t-t) by
        rw [sub_self]; exact h _)
    simp only [← shift_add,sub_add_cancel] at u
    exact u
  have k := translate_cont hn i b
  have eq : translate hn i f = fun t => (∫ s in (0:ℝ)..t, translate hn i b s) + f := by
    funext t
    ext1 U
    let M := ContinuousMap.evalCLM ℝ (M := ℂ) U
    change f (shift hn i t U) = M (∫ s in (0:ℝ)..t, translate hn i b s) + f U
    rw [← M.intervalIntegral_comp_comm (k.intervalIntegrable _ _)]
    have w : Continuous (fun t => b (shift hn i t U)) :=
      M.continuous.comp k
    change _ = (∫ s in (0:ℝ)..t, b (shift hn i s U)) + f U
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d U s)
      (w.intervalIntegrable _ _),shift_zero,sub_add_cancel]
  have a := intervalIntegral.integral_hasDerivAt_right
    (k.intervalIntegrable (0:ℝ) 0) k.stronglyMeasurable.stronglyMeasurableAtFilter k.continuousAt
  rw [translate_zero] at a
  rw [eq]
  exact a.add_const _

end KSVacuum.Physical.Slice
