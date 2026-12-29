import KSVacuum.CoverKernelSemigroupIntegral

/-!
# Testing a symmetric continuous kernel against continuous states
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro.Evolution
open Haar Tensor

open Function (uncurry)
variable {N : ℕ} {F G : FieldKernel (Edge N)}
  (h : Continuous (uncurry F)) (k : Continuous (uncurry G)) (u v : Hilbert N)

theorem wave_pair (ψ : C(Config N,ℂ)) :
    ⟪Physical.wave N ψ,v⟫_ℂ = ∫ U, conj (ψ U) * v U ∂law N := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [wave_value ψ] with U e
  rw [e,RCLike.inner_apply,mul_comm]

theorem symmetric_pair (s : ∀ U V, F U V = F V U) (ψ : C(Config N,ℂ)) :
    ⟪Physical.wave N ψ,operator h v⟫_ℂ =
      ∫ V, conj (∫ U, (F V U:ℂ) * ψ U ∂law N) * v V ∂law N := by
  rw [wave_pair]
  have d : Continuous (fun z : Config N × Config N => conj (ψ z.1) * (F z.1 z.2:ℂ)) :=
    ((ψ.continuous.comp continuous_fst).star).mul (Complex.continuous_ofReal.comp h)
  have w : Integrable (uncurry (fun U V => conj (ψ U) * (F U V:ℂ) * v V))
      ((law N).prod (law N)) :=
    bounded_pair v ⟨_,d⟩
  have p := integral_integral_swap w
  simp_rw [integral_mul_const,mul_assoc,integral_const_mul] at p
  refine Eq.trans ?_ (p.trans ?_)
  · apply integral_congr_ae
    filter_upwards [operator_value h v] with U e
    rw [e]
  apply integral_congr_ae
  filter_upwards with V
  rw [← integral_conj]
  apply congrArg (· * v V)
  apply integral_congr_ae
  filter_upwards with U
  rw [map_mul,Complex.conj_ofReal,mul_comm,s U V]

end KSVacuum.Physical.PW.Micro.Evolution
