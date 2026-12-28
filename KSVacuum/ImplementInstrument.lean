import KSVacuum.ImplementAggregate

/-!
# Unnormalized branches of a repeated energy test on a mixed input
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace KSVacuum.Measurement.Selection.Implementation
open KSVacuum.Measurement.Fourier

set_option maxRecDepth 8000

variable {α β κ ι : Type} [Fintype α] [Fintype β] [Fintype κ] [Fintype ι]
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {δ η : ℝ}

abbrev KeepsMass (R : E → β → E) := ∀ v, ∑ y, ‖R v y‖^2 = ‖v‖^2
def Contracts (R : E → β → E) := ∀ v, ∑ y, ‖R v y‖^2 ≤ ‖v‖^2
def Approximates (R T : E → β → E) (δ : ℝ) :=
  ∀ v, ∑ y, ‖R v y - T v y‖^2 ≤ (δ * ‖v‖)^2

variable {R T : E → β → E} (w : Mixed α E)

omit [InnerProductSpace ℂ E] in
theorem KeepsMass.contracts (h : KeepsMass R) : Contracts R := fun v => (h v).le

def coeff (i : α) : ℂ := Real.sqrt (w.law.weight i)

omit [InnerProductSpace ℂ E] in
theorem coeff_sq (i : α) : ‖coeff w i‖^2 = w.law.weight i := by
  rw [coeff,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (w.law.nonneg i)]

def measured (h : Contracts R) : Branches (α × β) E where
  u z := coeff w z.1 • R (w.state z.1) z.2
  total := by
    rw [Fintype.sum_prod_type]
    simp only [norm_smul,mul_pow,coeff_sq,← mul_sum]
    apply w.law.mean_le
    intro i
    exact (h _).trans_eq (by rw [w.unit,one_pow])

theorem measured_near (h : Contracts R) (k : Contracts T) (q : Approximates R T δ) :
    (measured w h).Near (measured w k) δ := by
  rw [Branches.Near,Fintype.sum_prod_type]
  simp only [measured,← smul_sub,norm_smul,mul_pow,coeff_sq,← mul_sum]
  apply w.law.mean_le
  intro i
  exact (q _).trans_eq (by rw [w.unit,mul_one])

theorem measured_exact (h : KeepsMass R) (z : α × β) :
    ‖(measured w h.contracts).u z‖^2 = (normalize w R h).law.weight z := by
  rw [measured,norm_smul,mul_pow,coeff_sq]
  rfl

theorem measured_value (h : KeepsMass R) (z : α × β) (D : Effect E) :
    D.value ((measured w h.contracts).u z) =
      (normalize w R h).law.weight z * D.value ((normalize w R h).state z) := by
  change D.value (coeff w z.1 • _) = (w.law.weight z.1 * ‖R (w.state z.1) z.2‖^2) *
    D.value (Branches.normalized (w.state z.1) (R (w.state z.1) z.2))
  rw [D.scale,coeff_sq,mul_assoc,normalize_value]

end KSVacuum.Measurement.Selection.Implementation
