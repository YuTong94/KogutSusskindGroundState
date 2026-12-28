import KSVacuum.FiniteHamiltonian

/-!
# The sesquilinear electric form on the strong-derivative domain
-/

noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical

variable {N : ℕ} {hn : 0 < N} {j : Sector}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def electric (v w : States hn j) : ℂ :=
  ∑ i, ⟪partialD hn j i v,partialD hn j i w⟫_ℂ

theorem electric_diag (v : States hn j) : electric v v = (casimir v:ℂ) := by
  simp only [electric,casimir,inner_self_eq_norm_sq_to_K,Complex.ofReal_sum,
    Complex.ofReal_pow,RCLike.ofReal_eq_complex_ofReal]

theorem electric_flip (v w : States hn j) : conj (electric v w) = electric w v := by
  simp only [electric,map_sum,inner_conj_symm]

theorem electric_add (v w z : States hn j) : electric v (w+z) = electric v w + electric v z := by
  simp only [electric,map_add,inner_add_right,sum_add_distrib]

theorem electric_smul (v w : States hn j) (c : ℂ) : electric v (c • w) = c * electric v w := by
  simp only [electric,map_smul,inner_smul_right,mul_sum]

theorem electric_zero (v : States hn j) : electric v 0 = 0 := by simp [electric]

theorem electric_sum (v w z : States hn j) : electric (v+w) z = electric v z + electric w z := by
  simp only [electric,map_add,inner_add_left,sum_add_distrib]

theorem electric_sub (v w z : States hn j) : electric (v-w) z = electric v z - electric w z := by
  simp only [electric,map_sub,inner_sub_left,sum_sub_distrib]

theorem electric_split {v w : States hn j} (h : electric w v = 0) :
    casimir (v+w) = casimir v + casimir w := by
  have e : electric v w = 0 := by rw [← electric_flip,h,map_zero]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,← electric_diag,electric_add,electric_sum,electric_sum,e,h,
    electric_diag,electric_diag,zero_add,add_zero]

attribute [local instance] complete

theorem kinetic_pair [FiniteDimensional ℂ E] (U : E →ₗᵢ[ℂ] States hn j) (v w : E) :
    ⟪v,kinetic U w⟫_ℂ = electric (U v) (U w) := by
  rw [kinetic,LinearMap.sum_apply,inner_sum,electric]
  refine sum_congr rfl fun i _ => ?_
  change ⟪v,ContinuousLinearMap.adjoint (fieldDerivative U i)
    (fieldDerivative U i w)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  rfl

end KSVacuum.Physical
