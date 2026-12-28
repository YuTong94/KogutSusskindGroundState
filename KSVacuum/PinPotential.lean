import KSVacuum.TwoPinBands

/-!
# Marginalization of a bounded-above log weight on a finite box

Base measures need only be finite and nonzero, so ordinary Lebesgue
measure restricted to the cube can be used directly.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal
namespace KSVacuum.Bands

variable {I J Ω : Type} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace Ω]
    {μ : Measure I} {ν : Measure J} {ρ : Measure Ω} {D E L : ℝ}

structure Potential (I : Type) [MeasurableSpace I] where
  F : I → ℝ
  meas : Measurable F
  M : ℝ
  bound : ∀ x, F x ≤ M

namespace Potential

def pull (f : Potential I) {g : J → I} (h : Measurable g) : Potential J :=
  ⟨f.F ∘ g,f.meas.comp h,f.M,fun _ => f.bound _⟩

theorem int (f : Potential I) (μ : Measure I) [IsFiniteMeasure μ] :
    Integrable (fun x => exp (f.F x)) μ := by
  refine (integrable_const (exp f.M)).mono' f.meas.exp.aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by
    rw [norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (f.bound _)

def prob (f : Potential I) (μ : Measure I) [IsFiniteMeasure μ] [NeZero μ] :=
  PinLaw.normalize f.meas (f.int μ)

variable (f : Potential (I × J))

def sectionAt (x : I) : Potential J :=
  f.pull (g := fun y => (x,y)) (measurable_const.prodMk measurable_id)

def swap : Potential (J × I) := f.pull measurable_swap

variable (ν : Measure J) [IsFiniteMeasure ν] [NeZero ν]

def reduce : Potential I where
  F x := Cube.logIntegral ν (f.sectionAt x).F
  meas := (f.meas.exp.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable.log
  M := log (ν.real univ * exp f.M)
  bound x := by
    apply log_le_log (integral_exp_pos ((f.sectionAt x).int ν))
    simpa only [integral_const,smul_eq_mul] using integral_mono ((f.sectionAt x).int ν)
      (integrable_const (exp f.M)) (fun y => exp_le_exp.mpr (f.bound (x,y)))

theorem reduce_exp (x : I) : exp ((f.reduce ν).F x) = ∫ y, exp (f.F (x,y)) ∂ν :=
  exp_log (integral_exp_pos ((f.sectionAt x).int ν))

variable (μ : Measure I) [IsFiniteMeasure μ]

theorem reduce_log : Cube.logIntegral μ (f.reduce ν).F = Cube.logIntegral (μ.prod ν) f.F := by
  unfold Cube.logIntegral
  simp_rw [f.reduce_exp ν]
  rw [integral_prod _ (f.int (μ.prod ν))]

omit [NeZero ν] in
theorem swap_log :
    Cube.logIntegral (ν.prod μ) f.swap.F = Cube.logIntegral (μ.prod ν) f.F := by
  unfold Cube.logIntegral
  rw [integral_prod _ (f.swap.int (ν.prod μ)),integral_prod_symm _ (f.int (μ.prod ν))]
  rfl

end Potential
end KSVacuum.Bands
