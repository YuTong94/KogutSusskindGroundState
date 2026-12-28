import KSVacuum.PWSupport
import KSVacuum.PolynomialEigenvalues

/-!
# Triangularity of the electric operator against the product basis
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Tensor Test Quadrature Poly
variable {N n : ℕ} {hn : 0 < N}

theorem error_zero (hn : 0 < N) (i : Multi N n) (w : Word N)
    (h : w.length ≤ total i) :
    ⟪wave N (Tensor.psi i),wave N (laplace hn (word w))⟫_ℂ =
    (energy i:ℂ) * ⟪wave N (Tensor.psi i),wave N (word w)⟫_ℂ := by
  have z : ⟪wave N (Tensor.psi i), wave N (laplace hn (word w) -
      (value w:ℂ) • word w)⟫_ℂ = 0 := by
    apply span_orthogonal _ (laplace_lower hn w)
    rintro f ⟨v,rfl,_,lt⟩
    apply low_ne i v (lt.le.trans h)
    intro he
    have : v.length = total i := by rw [length_eq,he]; rfl
    omega
  rw [map_sub,map_smul,inner_sub_right,inner_smul_right,sub_eq_zero] at z
  rw [z]
  by_cases a : degree w = profile i
  · rw [value,a]; rfl
  · rw [low_ne i w h a,mul_zero,mul_zero]

def action (hn : 0 < N) (i : Multi N n) :=
  kinetic (embed hn .full n) (state hn i)

theorem action_word (hn : 0 < N) (i : Multi N n) (w : Word N)
    (hw : Fits w n) (h : w.length ≤ total i) :
    ⟪(action hn i).val,wave N (word w)⟫_ℂ =
    (energy i:ℂ) * ⟪(state hn i).val,wave N (word w)⟫_ℂ := by
  let u : band hn .full n := ⟨wave N (word w),of_cut (word_mem hw),(basisWord hn w).property⟩
  change ⟪kinetic (embed hn .full n) (state hn i),u⟫_ℂ = _
  rw [kinetic_symmetric,kinetic_pair]
  change electric (embed hn .full n (state hn i)) (basisWord hn w) = _
  rw [word_pair]
  exact error_zero hn i w h

theorem upper_pair (hn : 0 < N) (i j : Multi N n) (h : total j ≤ total i) :
    ⟪action hn i,state hn j⟫_ℂ = (energy i:ℂ)*⟪state hn i,state hn j⟫_ℂ := by
  have z : ⟪(action hn i).val - (energy i:ℂ) • (state hn i).val,
      wave N (Tensor.psi j)⟫_ℂ = 0 := by
    apply span_orthogonal _ (product_degree j)
    rintro g ⟨w,hw,rfl⟩
    have hl : w.length ≤ total j := by
      rw [length_eq]
      exact sum_le_sum (fun e _ => hw e)
    rw [inner_sub_left,inner_smul_left,Complex.conj_ofReal,
      action_word hn i w (fun e => (hw e).trans (Nat.le_of_lt_succ (j e).1.isLt)) (hl.trans h),
      sub_self]
  rw [inner_sub_left,inner_smul_left,Complex.conj_ofReal,sub_eq_zero] at z
  exact z

end KSVacuum.Physical.PW
