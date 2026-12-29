import KSVacuum.ArrayChartTransition

/-!
# Differentiability transported from moving to fixed Haar charts
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Topology Set Metric
open scoped ContDiff ENNReal Classical
namespace KSVacuum.Atlas.ArrayChart

open Haar
variable {I : Type} [Fintype I] {d : ℝ} (h : LinkBox d)
  (g u : I → SU2) (x y : I → Color)
variable (f : (I → SU2) → (I → SU2))

def relative (x : I → Color) := read (f g) (f (put g x))

def jacobian (f : (I → SU2) → (I → SU2)) (u : I → SU2) :=
  |(fderiv ℝ (relative u f) 0).det|

structure Regular (u : I → SU2) : Prop where
  continuous : ContinuousAt f u
  deriv : DifferentiableAt ℝ (relative u f) 0

omit [Fintype I] in
@[simp] theorem relative_zero : relative g f 0 = 0 := by simp [relative]

theorem read_put_smooth (n : ℕ) :
    ContDiff ℝ n (fun y => read g (put u y)) := by
  apply contDiff_pi.mpr
  intro i
  simpa only [read,put,move,Function.comp_def,mul_assoc] using
    (move_smooth (u i * (g i)⁻¹) n).comp
      (show ContDiff ℝ n (fun y : I → Color => y i) by fun_prop)

include h

theorem region_mem : region d g ∈ 𝓝 g :=
  (region_open _ _).mem_nhds (by simpa using put_mem h g 0 (zero_mem h))

theorem transition_near (t : ContinuousAt f (put g x)) :
    relative g f =ᶠ[𝓝 x] (fun z => read (f g) (put (f (put g x)) z)) ∘
      (relative (put g x) f ∘ change x) := by
  have a := (put_cont g).continuousAt (x := x)
  have b := t.comp a
  filter_upwards [a.eventually (region_mem h (put g x)),b.eventually (region_mem h (f (put g x)))]
    with y p q
  simp only [Function.comp_apply]
  rw [← change_eq g,relative,relative,put_read _ _ p,put_read _ (f (put g y)) q]

omit h in
theorem transport {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {q a b c : E → E} (e : q =ᶠ[𝓝 x] c ∘ (b ∘ a))
    (ha : DifferentiableAt ℝ a x) (hz : a x = 0) (hb : DifferentiableAt ℝ b 0)
    (hc : Differentiable ℝ c) : DifferentiableAt ℝ q x := by
  rw [e.differentiableAt_iff]
  rw [← hz] at hb
  exact (hc _).comp x (hb.comp x ha)

theorem relative_deriv (a : Regular f (put g x)) :
    DifferentiableAt ℝ (relative g f) x :=
  transport (E := I → Color) (a := change x) (b := relative (put g x) f)
    (c := fun y => read (f g) (put (f (put g x)) y)) (q := relative g f) (x := x)
    (transition_near h g x f a.continuous) (change_deriv x).differentiableAt
    (change_center x) a.deriv ((read_put_smooth (f g) (f (put g x)) 1).differentiable (by simp))

end KSVacuum.Atlas.ArrayChart
