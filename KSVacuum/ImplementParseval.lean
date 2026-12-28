import KSVacuum.ImplementRepeated

/-!
# Parseval for a vector-valued Fourier clock on an arbitrary register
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
variable {M : ℕ}

def transform (u : Fin M → E) (y : Fin M) := ∑ i : Fin M, mode 0 y i • u i

theorem orthogonal_vectors (u : Fin M → E) (i k : Fin M) :
    ∑ y : Fin M, ⟪mode 0 y i • u i,mode 0 y k • u k⟫_ℂ =
      (if k = i then (M:ℂ) else 0) * ⟪u i,u k⟫_ℂ := by
  simp only [inner_smul_left,inner_smul_right,← mul_assoc,← sum_mul]
  rw [← orthogonal 0 k i]

theorem parseval (u : Fin M → E) :
    ∑ y, ‖transform u y‖^2 = M * ∑ i, ‖u i‖^2 := by
  apply Complex.ofReal_injective
  have h (x : E) : (↑‖x‖:ℂ)^2 = ⟪x,x⟫_ℂ := (inner_self_eq_norm_sq_to_K x).symm
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_natCast,
    h,transform,sum_inner,inner_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp [orthogonal_vectors]

def fourier (A : Fin M → E →L[ℂ] E) (y : Fin M) : E →L[ℂ] E :=
  (M:ℂ)⁻¹ • ∑ j : Fin M, mode 0 y j • A j

theorem fourier_apply (A : Fin M → E →L[ℂ] E) (x : E) (y : Fin M) :
    run (fourier A) x y = (M:ℂ)⁻¹ • transform (fun j => A j x) y := by
  simp only [run,fourier,_root_.sum_apply,smul_apply,transform]

theorem fourier_mass (hM : 0 < M) (A : Fin M → E →L[ℂ] E) (x : E) :
    ∑ y, ‖run (fourier A) x y‖^2 = (∑ i, ‖A i x‖^2)/M := by
  simp only [fourier_apply,norm_smul,norm_inv,Complex.norm_natCast,mul_pow,
    ← mul_sum,parseval]
  field_simp

variable {A C : Fin M → E →L[ℂ] E}

theorem fourier_bound (hM : 0 < M) {z : ℝ} {x : E} (h : ∀ i, ‖A i x‖ ≤ z) :
    ∑ y, ‖run (fourier A) x y‖^2 ≤ z^2 := by
  rw [fourier_mass hM,div_le_iff₀ (by positivity)]
  exact (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) _).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm])

theorem fourier_contract (hM : 0 < M) (h : ∀ i x, ‖A i x‖ ≤ ‖x‖) :
    Contracts (run (fourier A)) := fun x => fourier_bound hM (fun i => h i x)

theorem fourier_near (hM : 0 < M) (h : ∀ i x, ‖A i x-C i x‖ ≤ δ * ‖x‖) :
    Approximates (run (fourier A)) (run (fourier C)) δ := by
  intro x
  have t (y : Fin M) : run (fourier A) x y - run (fourier C) x y =
      run (fourier (fun i => A i-C i)) x y := by
    simp only [fourier_apply,transform,sub_apply,smul_sub,sum_sub_distrib]
  simp_rw [t]
  exact fourier_bound hM (fun i => h i x)

theorem standard [CompleteSpace E] (H : E →L[ℂ] E) (B : ℝ) :
    fourier (fun i : Fin M => controlled B i.val H) =
      (readout H B : Fin M → E →L[ℂ] E) := by
  funext y
  simp only [fourier,mode,Fourier.offset,zero_sub,mul_neg,readout]

end KSVacuum.Measurement.Selection.Implementation
