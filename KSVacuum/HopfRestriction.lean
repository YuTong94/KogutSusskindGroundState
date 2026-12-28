import KSVacuum.HopfCircle
import KSVacuum.HopfInterpolation
import KSVacuum.CircleRestriction

/-!
# Every degree n wave on a link has circle bandwidth at most n
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

open Physical Physical.Tensor Physical.Test Finset
open scoped InnerProductSpace ComplexConjugate

variable {n k : ℕ} {f g : Functions₁}
open Polynomial

theorem plane (z : ℂ) (hz : ‖z‖ = 1) : z.re^2 + z.im^2 = 1 := by
  rw [sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz,one_pow]

theorem real_eval (z : ℂ) (hz : ‖z‖ = 1) :
    Poly.realPoly.eval z = z * (z.re:ℂ) := by
  have h := plane z hz
  apply Complex.ext <;> simp [Poly.realPoly,pow_two] <;> nlinarith

theorem imag_eval (z : ℂ) (hz : ‖z‖ = 1) :
    Poly.imagPoly.eval z = z * (z.im:ℂ) := by
  have h := plane z hz
  apply Complex.ext <;> simp [Poly.imagPoly,pow_two] <;> nlinarith

namespace Direction
variable (a : Direction) (p : GroupQ)

def Clears (n : ℕ) (f : Functions₁) :=
  ∃ P : Polynomial ℂ, P.natDegree ≤ 2*n ∧
    ∀ z (hz : ‖z‖ = 1), P.eval z = z^n * f (a.circle p z hz)

theorem letter_clears (v : ℍ) : a.Clears p 1 (letter v) := by
  refine ⟨C (⟪v,reprQ p⟫_ℝ:ℂ) * Poly.realPoly +
    C (⟪v,a.u * reprQ p⟫_ℝ:ℂ) * Poly.imagPoly,?_,?_⟩
  · apply natDegree_add_le_of_degree_le
    · apply (natDegree_C_mul_le _ _).trans
      rw [Poly.realPoly]
      exact (natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le (by simp) (by simp))
    apply (natDegree_C_mul_le _ _).trans
    rw [Poly.imagPoly]
    exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))
  intro z hz
  rw [eval_add,eval_mul,eval_C,eval_mul,eval_C,real_eval _ hz,imag_eval _ hz,pow_one]
  change _ = z * (⟪v,reprQ (a.circle p z hz)⟫_ℝ:ℂ)
  rw [circle_val,line,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,inner_add_right,
    real_inner_smul_right,real_inner_smul_right]
  push_cast
  ring

theorem clears (hf : f ∈ polys n) : a.Clears p n f := by
  refine polys_induct (P := a.Clears p) hf ⟨1,by simp,fun _ _ => by simp⟩
    (fun _ => ⟨0,by simp,fun _ _ => by simp⟩) ?_ ?_ ?_ ?_
  · rintro k n g h ⟨P,l,r⟩
    refine ⟨X^(n-k)*P,natDegree_mul_le.trans ?_,fun z hz => ?_⟩
    · rw [natDegree_X_pow]
      omega
    rw [eval_mul,eval_pow,eval_X,r _ hz,← mul_assoc,← pow_add,Nat.sub_add_cancel h]
  · rintro k g v ⟨P,l,r⟩
    obtain ⟨Q,hq,e⟩ := a.letter_clears p v
    refine ⟨Q*P,natDegree_mul_le.trans (by omega),fun z hz => ?_⟩
    rw [eval_mul,e _ hz,r _ hz,pow_one,pow_succ,mul_apply]
    ring
  · rintro k g h ⟨P,l,r⟩ ⟨Q,hq,e⟩
    exact ⟨P+Q,natDegree_add_le_of_degree_le l hq,
      fun z hz => by rw [eval_add,r _ hz,e _ hz,add_apply,mul_add]⟩
  rintro k g y ⟨P,l,r⟩
  exact ⟨C y*P,(natDegree_C_mul_le _ _).trans l,fun z hz => by
    rw [eval_mul,eval_C,r _ hz,smul_apply,smul_eq_mul,mul_left_comm]⟩

end Direction

end KSVacuum.Quadrature.Hopf
