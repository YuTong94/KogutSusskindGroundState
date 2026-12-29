import KSVacuum.EllipticCoverEnergyFlowComplex

/-!
# Polarizing a finite combination before integration
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

namespace Flow

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {c B H P t : ℝ} {F G : ℝ → Fin 3 → E}
variable (J : Finset I) (A : I → ℝ → Fin 3 → E) (b : I → ℂ)

def combine (J : Finset I) (A : I → ℝ → Fin 3 → E) (b : I → ℂ) :=
  fun t => ∑ i ∈ J, b i • A i t

theorem combine_cont (h : ∀ i, Continuous (A i)) : Continuous (combine J A b) :=
  continuous_finsetSum _ fun i _ => (h i).const_smul (b i)

theorem density_sum (c : ℝ) (t : ℝ) :
    density c (F t) (combine J A b t) = ∑ i ∈ J, b i * density c (F t) (A i t) := by
  simp only [density,combine,Finset.sum_apply,Pi.smul_apply,inner_sum,inner_smul_right,← sum_add_distrib,
    mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem integralPair_sum (c : ℝ) (h : ∀ i, Continuous (A i)) (f : Continuous F) :
    integralPair c F (combine J A b) = ∑ i ∈ J, b i * integralPair c F (A i) := by
  have q (i : I) (_ : i ∈ J) :
      IntervalIntegrable (fun t => b i * density c (F t) (A i t)) MeasureTheory.volume 0 1 :=
    ((density_cont c f (h i)).intervalIntegrable _ _).const_mul _
  simp only [integralPair,density_sum,intervalIntegral.integral_finsetSum q,
    intervalIntegral.integral_const_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem integralPair_conj (c : ℝ) (h : Continuous G) (f : Continuous F) :
    conj (integralPair c F G) = integralPair c G F := by
  rw [integralPair,integralPair,map_mul,map_div₀,map_one,map_ofNat]
  congr 1
  have r := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
    ((density_cont c f h).intervalIntegrable (μ := MeasureTheory.volume) 0 1)
  refine r.symm.trans ?_
  apply intervalIntegral.integral_congr
  intro t _
  change conj (density c (F t) (G t)) = _
  simp only [density,map_add,map_mul,map_inv₀,Complex.conj_ofReal,inner_conj_symm]

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
