import KSVacuum.MeshVolume

/-!
# A triangular Jacobian with arbitrary ties in the ordering
-/

noncomputable section
open MeasureTheory Finset
namespace KSVacuum.QuotientVolume

variable {N n m T d : ℕ}

variable {I : Type} [Fintype I]

def Ranked (A : (I → ℝ) →ₗ[ℝ] (I → ℝ)) (r : I → ℕ) (w : I → ℝ) : Prop :=
  ∀ i x, (∀ j, r j < r i → x j = 0) → A x i = w i * x i

theorem Ranked.det {A : (I → ℝ) →ₗ[ℝ] (I → ℝ)} {r : I → ℕ} {w : I → ℝ}
    (h : Ranked A r w) : A.det = ∏ i, w i := by
  classical
  have a (i j : I) (e : r i ≤ r j) :
      LinearMap.toMatrix' A i j = w i * (Pi.single j 1 : I → ℝ) i := by
    rw [LinearMap.toMatrix'_apply]
    apply h
    intro b hb
    exact Pi.single_eq_of_ne (show b ≠ j by rintro rfl; omega) _
  rw [← LinearMap.det_toMatrix',Matrix.det_apply,sum_eq_single (1 : Equiv.Perm I)]
  · simp [fun i => a i i le_rfl]
  · intro σ _ hs
    have e : ∃ i, σ i ≠ i ∧ r (σ i) ≤ r i := by
      by_contra! b
      have l : ∃ i, σ i ≠ i := by
        by_contra! t
        exact hs (Equiv.ext t)
      have u (i : I) : r i ≤ r (σ i) := by
        by_cases d : σ i = i
        · rw [d]
        exact (b i d).le
      obtain ⟨i,v⟩ := l
      have q := sum_lt_sum (s := univ) (fun i _ => u i) ⟨i,mem_univ _,b i v⟩
      rw [Equiv.sum_comp σ r] at q
      exact lt_irrefl _ q
    obtain ⟨i,b,v⟩ := e
    rw [prod_eq_zero (mem_univ i) (by rw [a _ _ v,Pi.single_eq_of_ne b,mul_zero]),smul_zero]
  simp

theorem preserving {A : (I → ℝ) →ₗ[ℝ] (I → ℝ)} (h : A.det = 1) :
    MeasurePreserving A volume volume := by
  refine ⟨A.continuous_of_finiteDimensional.measurable,?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (show A.det ≠ 0 by rw [h]; norm_num)]
  simp [h]

end KSVacuum.QuotientVolume
