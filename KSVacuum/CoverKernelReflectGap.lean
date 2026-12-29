import KSVacuum.CoverKernelReflectPlaneKernel
import KSVacuum.CoverKernelReflectStripKernel

/-!
# An elementary unmarked interval is exactly the projected transfer
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

variable {N M : ℕ} [NeZero N] [NeZero M] {K : Layer N M → Layer N M → ℝ}

omit [NeZero N] [NeZero M] in
theorem strip_zero (A B : Layer N M) (x : Fin 0 → Layer N M) (g : Fin 1 → Frames N M) :
    stripDensity K (withEnds A B x,g) = K A (twist (g 0) B) := by
  rw [stripDensity,Fin.prod_univ_one]
  change K (withEnds A B x 0) (twist (g 0) (withEnds A B x (Fin.last 1))) = _
  rw [ends_first,ends_last]

theorem empty_strip (h : Mark K) :
    stripKernel K (fun _ : Strip N M 0 => 1) = transfer K := by
  funext A B
  have m : Measurable (fun g => K A (twist g B)) := by
    have b : Measurable (fun g : Frames N M => (A,twist g B)) := by
      unfold twist
      fun_prop
    exact h.measurable.comp b
  have e := measurePreserving_eval (fun _ => normalLaw N M) (0 : Fin 1)
  have q := integral_map (μ := rowLaw (normalLaw N M) 1)
    e.measurable.aemeasurable m.aestronglyMeasurable
  rw [e.map_eq] at q
  unfold stripKernel stripIntegral transfer
  simp only [one_mul,strip_zero,integral_const,probReal_univ,one_smul]
  exact q.symm

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
