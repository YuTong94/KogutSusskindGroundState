import KSVacuum.MinimizingSequence

/-!
# Weak eigenvalue equation for every variational level

Constrained stationarity first applies on the orthogonal complement.
Symmetry and the equations at earlier levels extend it to all tests.
-/

noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical

variable {N m : ℕ} {hn : 0 < N} {j : Sector}

theorem pair_finset (hm : 1 < m) (x u : ℝ) (v : States hn j)
    {ι : Type*} (f : ι → States hn j) (s : Finset ι) :
    pair hm x u v (∑ i ∈ s, f i) = ∑ i ∈ s, pair hm x u v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair,electric_zero]
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,pair_add,ih]

namespace Problem
variable (p : Problem N m) {n : ℕ} {w : p.State}

def prefixSum (n : ℕ) (w : p.State) :=
  ∑ i ∈ range n, ⟪p.vector i,w⟫_ℂ • p.vector i

def rest (n : ℕ) (w : p.State) := w - p.prefixSum n w

theorem coefficient (n : ℕ) (w : p.State) (i : ℕ) :
    ⟪p.vector i,p.prefixSum n w⟫_ℂ = if i < n then ⟪p.vector i,w⟫_ℂ else 0 := by
  rw [prefixSum,inner_sum]
  simp_rw [inner_smul_right (𝕜 := ℂ) (E := p.State),orthonormal_iff_ite.mp p.orth]
  simp

theorem rest_beyond (n : ℕ) (w : p.State) : p.Beyond n (p.rest n w) := by
  intro i hi
  rw [rest,inner_sub_right,p.coefficient,ite_eq_left hi,sub_self]

theorem constrained_real (h : p.Beyond n w) :
    (shifted p.hm p.x p.u (p.level n) w (p.vector n)).re = 0 := by
  have k (v : p.State) (hv : p.Beyond n v) :
      0 ≤ (shifted p.hm p.x p.u (p.level n) v v).re := by
    rw [shifted_diag,Complex.ofReal_re]
    exact sub_nonneg.mpr (p.lower hv)
  apply linear_zero (k _ h)
  intro t
  have z := k (p.vector n + (t:ℂ) • w) (by
    intro i hi
    rw [inner_add_right,p.perp hi,inner_smul_right (𝕜 := ℂ) (p.vector i) w,
      h i hi,mul_zero,zero_add])
  rwa [shifted_line,shifted_diag _ _ _ _ (p.vector n),Complex.ofReal_re,
    p.unit,one_pow,mul_one,level,sub_self,zero_add] at z

theorem constrained (h : p.Beyond n w) :
    pair p.hm p.x p.u w (p.vector n) = (p.level n:ℂ) * ⟪w,p.vector n⟫_ℂ := by
  apply sub_eq_zero.mp
  change shifted p.hm p.x p.u (p.level n) w (p.vector n) = 0
  have k := p.constrained_real (n := n) (w := Complex.I • w) (by
    intro i hi
    rw [inner_smul_right (𝕜 := ℂ) (p.vector i) w,h i hi,mul_zero])
  have z : shifted p.hm p.x p.u (p.level n) (Complex.I • w) (p.vector n) =
      -Complex.I * shifted p.hm p.x p.u (p.level n) w (p.vector n) := by
    rw [shifted,pair_scale,inner_smul_left (𝕜 := ℂ) w (p.vector n),Complex.conj_I,shifted]
    ring
  rw [z,neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg] at k
  exact Complex.ext (p.constrained_real h) k

theorem eigen (n : ℕ) (v : p.State) :
    pair p.hm p.x p.u v (p.vector n) = (p.level n:ℂ) * ⟪v,p.vector n⟫_ℂ := by
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    have k : pair p.hm p.x p.u (p.vector n) (p.prefixSum n v) = 0 := by
      rw [prefixSum,pair_finset]
      apply sum_eq_zero
      intro i hi
      rw [pair_smul,ih i (mem_range.mp hi),p.orth.inner_eq_zero (mem_range.mp hi).ne',
        mul_zero,mul_zero]
    have a : pair p.hm p.x p.u (p.prefixSum n v) (p.vector n) = 0 := by
      rw [← pair_flip,k,map_zero]
    have b : ⟪p.prefixSum n v,p.vector n⟫_ℂ = 0 := by
      rw [← inner_conj_symm,p.coefficient,ite_eq_right (lt_irrefl _),map_zero]
    have c := p.constrained (p.rest_beyond n v)
    have e : p.prefixSum n v + p.rest n v = v := add_sub_cancel _ _
    nth_rw 1 2 [← e]
    rw [pair_sum,a,zero_add,c,inner_add_left,b,zero_add]

end Problem
end KSVacuum.Physical
