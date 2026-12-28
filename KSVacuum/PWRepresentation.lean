import KSVacuum.PWCompose

/-!
# Multiplication and inversion for the normalized symmetric powers
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

variable {n : ℕ}

def weight (s : At n) : ℝ := (Real.sqrt (n.choose s.val))⁻¹

theorem weight_pos (s : At n) : 0 < weight s := by
  have := choose_pos s
  unfold weight
  positivity

theorem weight_sq (s : At n) : (weight s : ℂ)^2 = (n.choose s.val:ℂ)⁻¹ := by
  rw [← Complex.ofReal_pow,weight,inv_pow,Real.sq_sqrt (by positivity),
    Complex.ofReal_inv,Complex.ofReal_natCast]

def spin (q : GroupQ) (r s : At n) : ℂ := weight r * (weight s:ℂ) * element r s q

theorem psi_spin (r s : At n) (q : GroupQ) :
    psi r s q = (Real.sqrt ((n:ℝ)+1):ℂ) * spin q r s := by
  have h : factor r s = Real.sqrt ((n:ℝ)+1) * weight r * weight s := by
    rw [factor,Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity),weight,weight]
    ring
  rw [psi,h,Complex.ofReal_mul,Complex.ofReal_mul,spin]
  ring

theorem spin_pair (r t : At n) (p q : GroupQ) :
    (∑ s : At n, spin p r s * conj (spin q t s)) = spin (p*q⁻¹) r t := by
  simp only [spin,map_mul,Complex.conj_ofReal,← weighted_product,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [div_eq_mul_inv,← weight_sq]
  ring

theorem element_one (r s : At n) : element r s 1 = diag 1 r s := by
  apply kernel_unique (fun i j => element i j 1) (diag 1) _ r s
  intro z w
  have e : A 1 = 1 := rfl
  have u : B 1 = 0 := rfl
  rw [elements,diag_table,coherent,entry,e,u]
  simp

theorem spin_one (r s : At n) : spin 1 r s = if r = s then 1 else 0 := by
  rw [spin,element_one,diag]
  by_cases e : r = s
  · subst s
    rw [ite_eq_left rfl,ite_eq_left rfl,mul_one,← sq,weight_sq,inv_mul_cancel₀ (choose_ne r)]
  · simp [e]

theorem spin_inv (r s : At n) (p : GroupQ) : spin p⁻¹ r s = conj (spin p s r) := by
  have h := spin_pair r s 1 p
  simp only [spin_one,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true] at h
  exact h.symm

theorem spin_mul (p q : GroupQ) (r s : At n) :
    spin (p*q) r s = ∑ t : At n, spin p r t * spin q t s := by
  have h := spin_pair r s p q⁻¹
  simp only [spin_inv,starRingEnd_self_apply, inv_inv] at h
  exact h.symm

end KSVacuum.Physical.PW
