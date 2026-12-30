import KSVacuum.WeakSymbolImage

/-!
# A one-cell lower bound tests the entire symbol
-/

noncomputable section
open Finset Matrix Filter Topology Real
open scoped Classical ComplexConjugate
namespace KSVacuum.CircleLog.Probe
open Uneven.Slab

variable {I : Type} [Fintype I] {H : Kernel I} {α M a : ℝ}

theorem hermitian (s : ∀ m, (H (-m))ᵀ = H m) (t : ℝ) :
    (symbol (complexKernel H) t).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,symbol,Matrix.of_apply,scalar,
    complexKernel,cx_apply,← starRingEnd_apply,Complex.conj_tsum]
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun m => ?_
  have e := congrArg (fun B : Matrix I I ℝ => B i j) (s m)
  change H (-m) j i = H m i j at e
  simp [e,char_neg]

theorem test_norm (w : I → ℂ) : test w ⬝ᵥ test w = ∑ i, ‖w i‖^2 := by
  simp only [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_one,test]
  exact sum_congr rfl fun _ _ => square _

theorem test_symbol (ha : 0 ≤ α) (h : Localized α M (complexKernel H))
    (t : ℝ) (w : I → ℂ) :
    test w ⬝ᵥ (spatial 1 (rotate t) H *ᵥ test w) =
      (star w ⬝ᵥ (symbol (complexKernel H) t *ᵥ w)).re := by
  rw [dotProduct,dotProduct,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_one,Complex.re_sum,Pi.star_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [image ha h,test]
  exact dot _ _

def Lower (H : Kernel I) (a : ℝ) : Prop :=
  ∀ t : ℝ, ∀ v : Space I 1 × Fin 3 → ℝ, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (spatial 1 (rotate t) H *ᵥ v)

theorem Lower.symbol_bound (ha : 0 ≤ α) (h : Localized α M (complexKernel H))
    (l : Lower H a) (t : ℝ) (w : I → ℂ) :
    a * (∑ i, ‖w i‖^2) ≤ (star w ⬝ᵥ (symbol (complexKernel H) t *ᵥ w)).re := by
  rw [← test_norm,← test_symbol ha h]
  exact l _ _

end KSVacuum.CircleLog.Probe
