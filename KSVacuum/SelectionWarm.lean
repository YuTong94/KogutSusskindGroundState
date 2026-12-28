import KSVacuum.SelectionReport

/-!
# Ground projection tests on perturbed and replaced warm outputs
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace KSVacuum.Measurement.Selection
open KSVacuum.Measurement.Fourier

set_option maxRecDepth 8000

variable {α β κ ι : Type} [Fintype α] [Fintype β] [Fintype κ] [Fintype ι]
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open InnerProductSpace

theorem line_value (v x : E) : (⟪x,Adiabatic.line v x⟫_ℂ).re = weight v x := by
  rw [Adiabatic.line_apply,inner_smul_right,← inner_conj_symm x v,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  rfl

variable {v x y : E} {δ : ℝ}

def test (hv : ‖v‖ = 1) : Effect E where
  op := Adiabatic.line v
  bound := by rw [Adiabatic.line,norm_rankOne,hv,one_mul]
  positive := fun z => by rw [line_value]; exact sq_nonneg _

theorem test_eq (hv : ‖v‖ = 1) (w : Mixed α E) : w.value (test hv) = w.overlap v := by
  simp only [Mixed.value,Mixed.overlap,test,Effect.value,line_value]

theorem stable (hv : ‖v‖ = 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ = 1) (w : Mixed α E)
    (h : w.Within (Mixed.replace hx hy) δ) :
    weight v x - δ ≤ w.overlap v := by
  have k := h (test hv)
  rw [test_eq,test_eq] at k
  linarith only [Mixed.replace_lower hx hy v,(abs_le.mp k).1]

end KSVacuum.Measurement.Selection
