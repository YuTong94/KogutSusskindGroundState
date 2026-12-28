import KSVacuum.ImplementSum

/-!
# Contraction of the retained register under independent inputs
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

def retain (u : κ → E) (j : κ) := ((∏ i ∈ univ.erase j, ‖u i‖ : ℝ):ℂ) • u j

theorem retain_norm (u : κ → E) (j : κ) : ‖retain u j‖ = ∏ i, ‖u i‖ := by
  rw [retain,norm_smul,Complex.norm_real,Real.norm_of_nonneg
    (prod_nonneg fun _ _ => norm_nonneg _),mul_comm,mul_prod_erase _ (fun i => ‖u i‖) (mem_univ j)]

theorem retain_value (u : κ → E) (j : κ) (D : Effect E) :
    D.value (retain u j) = (∏ i ∈ univ.erase j, ‖u i‖^2) * D.value (u j) := by
  rw [retain,D.scale,Complex.norm_real,Real.norm_of_nonneg
    (prod_nonneg fun _ _ => norm_nonneg _),prod_pow]

theorem retain_change (u v : κ → E) (k j : κ) (h : ∀ i, i ≠ k → u i = v i) :
    ‖retain u j-retain v j‖ ≤ ∏ i, if i = k then ‖u i-v i‖ else ‖u i‖ := by
  have n (i) : 0 ≤ ‖u i‖ := norm_nonneg _
  rw [← mul_prod_erase _ _ (mem_univ k),ite_eq_left rfl]
  have p : (∏ i ∈ univ.erase k, if i = k then ‖u i-v i‖ else ‖u i‖) =
      ∏ i ∈ univ.erase k, ‖u i‖ := prod_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1
  rw [p]
  by_cases e : j = k
  · subst j
    have a : (∏ i ∈ univ.erase k, ‖v i‖) = ∏ i ∈ univ.erase k, ‖u i‖ :=
      prod_congr rfl fun i hi => by rw [h i (mem_erase.mp hi).1]
    rw [retain,retain,a,← smul_sub,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg (prod_nonneg fun i _ => n i),mul_comm]
  let r := ∏ i ∈ (univ.erase j).erase k, ‖u i‖
  have a : (∏ i ∈ univ.erase j, ‖u i‖) = ‖u k‖ * r :=
    (mul_prod_erase _ _ (mem_erase.mpr ⟨Ne.symm e,mem_univ _⟩)).symm
  have b : (∏ i ∈ univ.erase j, ‖v i‖) = ‖v k‖ * r := by
    rw [← mul_prod_erase _ _ (show k ∈ univ.erase j from mem_erase.mpr ⟨Ne.symm e,mem_univ _⟩)]
    exact congrArg (‖v k‖ * ·) (prod_congr rfl fun i hi => by rw [h i (mem_erase.mp hi).1])
  have c : (∏ i ∈ univ.erase k, ‖u i‖) = ‖u j‖ * r := by
    rw [← mul_prod_erase _ _ (show j ∈ univ.erase k from mem_erase.mpr ⟨e,mem_univ _⟩)]
    unfold r
    rw [erase_right_comm]
  have hr : 0 ≤ r := prod_nonneg fun i _ => n i
  rw [retain,retain,a,b,← h j e,← sub_smul,norm_smul,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_nonneg hr,c]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (abs_norm_sub_norm_le _ _) hr) (n j)).trans_eq (by ring)

end KSVacuum.Measurement.Selection.Implementation
