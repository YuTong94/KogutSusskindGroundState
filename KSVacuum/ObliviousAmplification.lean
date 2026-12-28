import KSVacuum.TaylorPulse

/-!
# Oblivious amplitude amplification, §8.3

Here P is the projection onto the prepared ancillas. The two
reflections implement the cubic 3A − 4AA* A on that block.
-/

noncomputable section
open ContinuousLinearMap
namespace KSVacuum.LCU

section Algebra
variable {R : Type*} [Ring R] [StarRing R] {P U : R}

def reflect (P : R) := 1-(P+P)
def amplify (P U : R) := -(U*reflect P*star U*reflect P*U)
def cubic (A : R) := let W := A*star A*A; A+A+A-(W+W+(W+W))

theorem neg_unitary (h : U ∈ unitary R) : -U ∈ unitary R := by
  rw [_root_.Unitary.mem_iff,star_neg,neg_mul_neg,neg_mul_neg]
  exact h

theorem reflection (h : P*P = P) (k : star P = P) : reflect P ∈ unitary R := by
  have e : star (reflect P) = reflect P := by rw [reflect,star_sub,star_add,k,star_one]
  rw [_root_.Unitary.mem_iff,e,and_self,reflect]
  simp only [sub_mul,mul_sub,one_mul,mul_one,add_mul,mul_add,h]
  abel

theorem amplified_unitary (h : P*P = P) (k : star P = P) (u : U ∈ unitary R) :
    amplify P U ∈ unitary R := by
  have r := reflection h k
  apply neg_unitary
  exact (unitary _).mul_mem ((unitary _).mul_mem
    ((unitary _).mul_mem ((unitary _).mul_mem u r) (_root_.Unitary.star_mem u)) r) u

theorem expanded (P : R) (u : U ∈ unitary R) :
    amplify P U = -(U-(P*U+P*U)-
      (U*P+U*P)+(U*P*star U*P*U+U*P*star U*P*U+
        (U*P*star U*P*U+U*P*star U*P*U))) := by
  have e (X : R) : U*(star U*X) = X := by rw [← mul_assoc,u.2,one_mul]
  simp only [amplify,reflect,sub_mul,mul_sub,mul_one,add_mul,mul_add,
    mul_assoc,e,u.1]
  abel

end Algebra

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (J : E →ₗᵢ[ℂ] F)

def project : F →L[ℂ] F := J.toContinuousLinearMap.comp (adjoint J.toContinuousLinearMap)

theorem cancel (v : E) : adjoint J.toContinuousLinearMap (J v) = v :=
  DFunLike.congr_fun J.adjoint_comp_self v

theorem project_apply (v : F) : project J v = J (adjoint J.toContinuousLinearMap v) := rfl

omit [CompleteSpace E] in
theorem product_apply (A B : E →L[ℂ] E) (v : E) : (A * B) v = A (B v) := rfl

theorem project_sq : project J * project J = project J := by
  ext1 v
  rw [product_apply,project_apply,project_apply,cancel]

theorem project_star : star (project J) = project J := by
  rw [project,star_eq_adjoint,adjoint_comp,adjoint_adjoint]

theorem sandwich_star (U : F →L[ℂ] F) : star (sandwich J U) = sandwich J (star U) := by
  rw [sandwich,star_eq_adjoint,adjoint_comp,adjoint_comp,adjoint_adjoint,star_eq_adjoint]
  rfl

theorem amplified_block {U : F →L[ℂ] F} (h : U ∈ unitary (F →L[ℂ] F)) :
    sandwich J (amplify (project J) U) = cubic (sandwich J U) := by
  rw [expanded _ h,cubic,sandwich_star]
  ext1 v
  simp only [sandwich,comp_apply,add_apply,neg_apply,sub_apply,product_apply,project_apply,
    LinearIsometry.coe_toContinuousLinearMap,map_add,map_neg,map_sub,cancel]
  abel

end KSVacuum.LCU
