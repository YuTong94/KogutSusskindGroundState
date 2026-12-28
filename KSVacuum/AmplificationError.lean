import KSVacuum.ObliviousAmplification

/-!
# Stability of oblivious amplification

On the operator unit ball the cubic is 15-Lipschitz. Its value at
exactly half a unitary is that unitary. Consequently a Taylor error
of at most 2⋅2⁻ᵏ costs at most 15⋅2⁻ᵏ on the successful block.
-/

noncomputable section
open ContinuousLinearMap
namespace KSVacuum.LCU

variable {R : Type*} [NormedRing R] {A B C D : R} {a b : ℝ}

theorem product_change (ha : ‖A‖ ≤ 1) (hd : ‖D‖ ≤ 1)
    (h : ‖A-C‖ ≤ a) (k : ‖B-D‖ ≤ b) : ‖A*B-C*D‖ ≤ b+a := by
  rw [show A*B-C*D = A*(B-D)+(A-C)*D by rw [mul_sub,sub_mul]; abel]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans k))
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hd).trans h)))

theorem cubic_lipschitz [StarRing R] [NormedStarGroup R]
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (h : ‖A-B‖ ≤ a) : ‖cubic A-cubic B‖ ≤ 15*a := by
  have v : ‖A*star A‖ ≤ 1 := (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) ha).trans (by rwa [norm_star]))
  have u := product_change v hb (product_change ha (by rwa [norm_star] : ‖star B‖ ≤ 1) h
    (show ‖star A-star B‖ ≤ a by rwa [← star_sub,norm_star])) h
  let Z := A*star A*A-B*star B*B
  rw [show cubic A-cubic B = ((A-B)+(A-B)+(A-B))-(Z+Z+(Z+Z)) by simp only [cubic,Z]; abel]
  have t : ‖Z+Z‖ ≤ (a+(a+a))+(a+(a+a)) := (norm_add_le _ _).trans (add_le_add u u)
  exact (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h h)) h))
    ((norm_add_le _ _).trans (add_le_add t t))).trans_eq (by ring))

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {U : E →L[ℂ] E} {V : F →L[ℂ] F}

theorem half_exact (hu : U ∈ unitary (E →L[ℂ] E)) :
    cubic ((1/2:ℂ) • U) = U := by
  have k : star (1/2:ℂ) = 1/2 := by simp
  simp only [cubic,star_smul,k,smul_mul_assoc,mul_smul_comm,hu.2,one_mul,smul_smul]
  module

theorem block_error (J : E →ₗᵢ[ℂ] F) (hu : U ∈ unitary (E →L[ℂ] E))
    (hv : V ∈ unitary (F →L[ℂ] F))
    (h : ‖sandwich J V - (1/2:ℂ) • U‖ ≤ a) :
    ‖sandwich J (amplify (project J) V) - U‖ ≤ 15*a := by
  rw [amplified_block J hv]
  have p := (sandwich_bound J _).trans (CStarRing.norm_le_one_of_mem_unitary hv)
  have q : ‖(1/2:ℂ) • U‖ ≤ 1 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
      (CStarRing.norm_le_one_of_mem_unitary hu)
  simpa only [half_exact hu] using cubic_lipschitz p q h

end KSVacuum.LCU
