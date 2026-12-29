import KSVacuum.RegularUpperPressureBox

/-!
# Exact tensor quadrature for a simple projection of plane fields
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice
variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
  (μ : Measure Ω) [IsFiniteMeasure μ] (g : SimpleFunc Ω Ω)

def atomWeight (i : g.range) := μ.real (g ⁻¹' {i.val})

def atomIndicator (i : g.range) := (g ⁻¹' {i.val}).indicator (fun _ => (1 : ℝ))

theorem atom_exact (f : (I → Ω) → ℝ) (x : I → Ω) :
    f (fun i => g (x i)) =
      ∑ y : I → g.range, (∏ i, atomIndicator g (y i) (x i)) * f (fun i => (y i).val) := by
  let w : I → g.range := fun i => ⟨g (x i),g.mem_range_self (x i)⟩
  rw [Fintype.sum_eq_single w]
  · simp [atomIndicator,w]
  intro y e
  obtain ⟨i,h⟩ := Function.ne_iff.mp e
  have d : x i ∉ g ⁻¹' {(y i).val} :=
    fun p => h (Subtype.ext (show g (x i) = (y i).val from p).symm)
  rw [Finset.prod_eq_zero (mem_univ i)
    (show atomIndicator g (y i) (x i) = 0 from Set.indicator_of_notMem d _),zero_mul]

theorem atom_integral (f : (I → Ω) → ℝ) :
    (∫ x, f (fun i => g (x i)) ∂Measure.pi (fun _ : I => μ)) =
      ∑ y : I → g.range, (∏ i, atomWeight μ g (y i)) * f (fun i => (y i).val) := by
  have e (y : I → g.range) :
      Integrable (fun x => (∏ i, atomIndicator g (y i) (x i)) * f (fun i => (y i).val))
        (Measure.pi (fun _ : I => μ)) := by
    refine (Integrable.fintype_prod (f := fun i => atomIndicator g (y i)) ?_).mul_const _
    exact fun _ => (integrable_const _).indicator (g.measurableSet_fiber _)
  simp_rw [atom_exact g f]
  rw [integral_finsetSum _ (fun i _ => e i)]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_mul_const,integral_fintype_prod_eq_prod
    (E := fun _ : I => Ω) (fun i => atomIndicator g (y i))]
  congr 1
  exact prod_congr rfl fun i _ => integral_indicator_one (g.measurableSet_fiber _)

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
