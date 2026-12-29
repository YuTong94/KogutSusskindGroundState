import KSVacuum.CoverKernelSemigroupIntegral

/-!
# Composition of the continuous kernels in product Haar space
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro.Evolution
open Haar Tensor

open Function (uncurry)
variable {N : ℕ} {F G : FieldKernel (Edge N)}
  (h : Continuous (uncurry F)) (k : Continuous (uncurry G)) (u v : Hilbert N)

theorem operator_chain : operator (field_continuous h k) v = operator h (operator k v) := by
  apply Lp.ext
  filter_upwards [operator_value (field_continuous h k) v,operator_value h (operator k v)]
    with U a b
  rw [a,b]
  have d : Continuous (fun z : Config N × Config N => (F U z.1:ℂ) * (G z.1 z.2:ℂ)) :=
    (Complex.continuous_ofReal.comp ((field_left h U).comp continuous_fst)).mul
      (Complex.continuous_ofReal.comp k)
  have w : Integrable (uncurry (fun Y V => (F U Y:ℂ) * (G Y V:ℂ) * v V))
      ((law N).prod (law N)) :=
    bounded_pair v ⟨_,d⟩
  have p := integral_integral_swap w
  simp_rw [integral_mul_const,mul_assoc,integral_const_mul] at p
  refine Eq.trans ?_ (p.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards with V
    change (∫ Y, F U Y * G Y V ∂law N : ℝ) * v V = _
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
  apply integral_congr_ae
  filter_upwards [operator_value k v] with Y e
  rw [e]

end KSVacuum.Physical.PW.Micro.Evolution
