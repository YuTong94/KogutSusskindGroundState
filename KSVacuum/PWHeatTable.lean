import KSVacuum.PWFreeKernel
import KSVacuum.PWCasimir

/-!
# The finite lattice series is the spectral kernel of the kinetic cutoff
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Real Tensor
variable {n N m : ℕ}

theorem link_sum (n : ℕ) (p q : GroupQ) :
    (linkSum n p q:ℂ) = ∑ i : Idx n, (decay20 i.1.val:ℂ)*phi i p*conj (phi i q) := by
  rw [linkSum,Complex.ofReal_sum,← Fin.sum_univ_eq_sum_range,Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [heatAtom,Complex.ofReal_mul,shell_real,shell,Fintype.sum_prod_type]
  simp only [mul_sum,phi,function,ContinuousMap.coe_mk,mul_assoc]

def eigenWeight (i : Multi N n) := exp (-20 * (energy i/2))

theorem weight_prod (i : Multi N n) : ∏ e, decay20 (i e).1.val = eigenWeight i := by
  simp only [eigenWeight,energy,profile,sum_div,mul_sum,exp_sum,decay20]

theorem lattice_sum (n : ℕ) (U V : Config N) :
    (partialKernel n U V:ℂ) = ∑ i : Multi N n,
      (eigenWeight i:ℂ)*Tensor.psi i U*conj (Tensor.psi i V) := by
  rw [partialKernel,Complex.ofReal_prod]
  simp_rw [link_sum n]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [prod_mul_distrib,psi_apply,← Complex.ofReal_prod,weight_prod,map_prod]

@[fun_prop] theorem kernel_cont (n N : ℕ) :
    Continuous (Function.uncurry (partialKernel (N := N) n)) := by
  have h : Continuous fun p : Config N × Config N => (partialKernel n p.1 p.2:ℂ) := by
    simp_rw [lattice_sum]
    fun_prop
  exact Complex.continuous_re.comp h

theorem finite_action (i : Multi N n) (U : Config N) (hn : 0 < N) :
    (∫ V, (partialKernel n U V:ℂ) * Tensor.psi i V ∂law N) =
      (eigenWeight i:ℂ) * Tensor.psi i U := by
  simp_rw [lattice_sum n,sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun _ _ => Quadrature.Hopf.int_compact (by fun_prop))]
  have e (j : Multi N n) :
      (∫ V, conj (Tensor.psi j V)*Tensor.psi i V ∂law N) = if j = i then 1 else 0 := by
    rw [← orthonormal_iff_ite.mp (Tensor.ortho hn n) j i]
    change _ = ⟪wave N (Tensor.psi j),wave N (Tensor.psi i)⟫_ℂ
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [wave_value (Tensor.psi j),wave_value (Tensor.psi i)] with V a b
    rw [a,b,RCLike.inner_apply,mul_comm]
  simp only [integral_const_mul,e,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]

end KSVacuum.Physical.PW
