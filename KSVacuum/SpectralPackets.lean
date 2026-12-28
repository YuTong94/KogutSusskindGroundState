import KSVacuum.WeakLevels

/-!
# Norm and energy identities for finite spectral sums
-/

noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.Problem

variable {N m n : ℕ} (p : Problem N m)

def packet (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] p.State where
  toFun z := ∑ i, z i • p.vector i.val
  map_add' v w := by simp [add_smul,sum_add_distrib]
  map_smul' c v := by simp [smul_sum,mul_smul]

theorem packet_eval (z : Fin n → ℂ) : p.packet n z = ∑ i, z i • p.vector i.val := rfl

theorem packet_coeff (z : Fin n → ℂ) (i : Fin n) :
    ⟪p.vector i.val,p.packet n z⟫_ℂ = z i :=
  (p.orth.comp Fin.val Fin.val_injective).inner_right_fintype z i

theorem packet_injective (n : ℕ) : Function.Injective (p.packet n) := by
  intro z w e
  funext i
  rw [← p.packet_coeff z i,e,p.packet_coeff]

theorem packet_norm (z : Fin n → ℂ) :
    ‖p.packet n z‖^2 = ∑ i, ‖z i‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_sum]
  have h := (p.orth.comp Fin.val Fin.val_injective).inner_sum z z univ
  rw [inner_self_eq_norm_sq_to_K] at h
  simp only [RCLike.ofReal_eq_complex_ofReal,RCLike.conj_mul,
    Complex.ofReal_pow] at h ⊢
  exact h

theorem packet_energy (z : Fin n → ℂ) :
    p.Q (p.packet n z) = ∑ i, p.level i.val * ‖z i‖^2 := by
  apply Complex.ofReal_injective
  rw [← pair_diag,Complex.ofReal_sum]
  nth_rw 2 [p.packet_eval]
  rw [pair_finset]
  refine sum_congr rfl fun i _ => ?_
  rw [pair_smul,p.eigen,← inner_conj_symm,p.packet_coeff,mul_left_comm,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_mul]

theorem packet_bound (z : Fin (n+1) → ℂ) :
    p.Q (p.packet _ z) ≤ p.level n * ‖p.packet _ z‖^2 := by
  rw [packet_energy,packet_norm,mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (p.ordered (Nat.le_of_lt_succ i.isLt)) (sq_nonneg _)

theorem prefix_packet (n : ℕ) (w : p.State) :
    p.prefixSum n w = p.packet n (fun i => ⟪p.vector i.val,w⟫_ℂ) := by
  rw [packet_eval,prefixSum]
  exact (Fin.sum_univ_eq_sum_range (fun i => ⟪p.vector i,w⟫_ℂ • p.vector i) n).symm

theorem prefix_norm (n : ℕ) (w : p.State) :
    ‖p.prefixSum n w‖^2 = ∑ i ∈ range n, ‖⟪p.vector i,w⟫_ℂ‖^2 := by
  rw [prefix_packet,packet_norm]
  exact Fin.sum_univ_eq_sum_range (fun i => ‖⟪p.vector i,w⟫_ℂ‖^2) n

theorem prefix_energy (n : ℕ) (w : p.State) :
    p.Q (p.prefixSum n w) = ∑ i ∈ range n, p.level i * ‖⟪p.vector i,w⟫_ℂ‖^2 := by
  rw [prefix_packet,packet_energy]
  exact Fin.sum_univ_eq_sum_range (fun i => p.level i * ‖⟪p.vector i,w⟫_ℂ‖^2) n

theorem split_norm (n : ℕ) (w : p.State) :
    ‖p.prefixSum n w‖^2 + ‖p.rest n w‖^2 = ‖w‖^2 := by
  have e : ⟪p.prefixSum n w,p.rest n w⟫_ℂ = 0 := by
    rw [prefixSum,sum_inner]
    apply sum_eq_zero
    intro i hi
    rw [inner_smul_left (𝕜 := ℂ) (p.vector i),p.rest_beyond n w i (mem_range.mp hi),mul_zero]
  rw [sq,sq,← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ e,rest,add_sub_cancel,sq]

theorem split_energy (n : ℕ) (w : p.State) :
    p.Q (p.prefixSum n w) + p.Q (p.rest n w) = p.Q w := by
  have e : pair p.hm p.x p.u (p.rest n w) (p.prefixSum n w) = 0 := by
    rw [prefixSum,pair_finset]
    apply sum_eq_zero
    intro i hi
    rw [pair_smul,p.eigen,← inner_conj_symm (p.rest n w) (p.vector i),p.rest_beyond n w i (mem_range.mp hi),
      map_zero,mul_zero,mul_zero]
  have f : pair p.hm p.x p.u (p.prefixSum n w) (p.rest n w) = 0 := by
    rw [← pair_flip,e,map_zero]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,← pair_diag,← pair_diag,← pair_diag]
  have k : p.prefixSum n w + p.rest n w = w := add_sub_cancel _ _
  exact (show pair p.hm p.x p.u (p.prefixSum n w + p.rest n w) (p.prefixSum n w + p.rest n w) = _
    from by rw [pair_add,pair_sum,pair_sum,e,f,add_zero,zero_add]).symm.trans (by rw [k])

end KSVacuum.Physical.Problem
