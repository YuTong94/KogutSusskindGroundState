import KSVacuum.WeakSymbolLower

/-!
# Uniform eigenvalue bounds and the Gaussian fibre from real one-cell estimates
-/

noncomputable section
open Finset Matrix Filter Topology Real
open scoped Classical ComplexConjugate
namespace KSVacuum.CircleLog.Probe
open Uneven.Slab

variable {I : Type} [Fintype I] {H : Kernel I} {α M a : ℝ}

theorem row (ha : 0 ≤ α) (h : Localized α M (complexKernel H)) (t : ℝ) (i : I) :
    (∑ j, ‖symbol (complexKernel H) t i j‖) ≤ M := by
  refine (Finset.sum_le_sum ?_).trans (h.rows i)
  intro j _
  have e := (scalar_sum ha (h.entry i j) t).norm
  refine (norm_tsum_le_tsum_norm e).trans (e.tsum_le_tsum ?_ (h.entry i j))
  intro m
  rw [norm_mul,character,wave_norm,one_mul,cost]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))

variable [DecidableEq I]

theorem eigen_upper {A : Square I} (s : A.IsHermitian)
    (b : ∀ i, (∑ j, ‖A i j‖) ≤ M) (i : I) : s.eigenvalues i ≤ M := by
  let v := s.eigenvectorBasis i
  obtain ⟨j,_,u⟩ := Finset.exists_max_image univ (fun k => ‖v k‖) ⟨i,mem_univ _⟩
  have p : 0 < ‖v j‖ := by
    by_contra! h
    have q : v = 0 := by
      ext1 k
      exact norm_le_zero_iff.mp ((u k (mem_univ _)).trans h)
    have f : ‖v‖ = 1 := s.eigenvectorBasis.orthonormal.norm_eq_one i
    simp [q] at f
  have e := congrFun (s.mulVec_eigenvectorBasis i) j
  apply le_of_mul_le_mul_right _ p
  calc
    _ ≤ ‖s.eigenvalues i‖ * ‖v j‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self _) p.le
    _ = ‖(A *ᵥ v) j‖ := by rw [e,Pi.smul_apply,norm_smul]
    _ ≤ ∑ k, ‖A j k * v k‖ := norm_sum_le _ _
    _ ≤ ∑ k, ‖A j k‖ * ‖v j‖ := by
      refine sum_le_sum fun k hk => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (u k hk) (norm_nonneg _)
    _ ≤ M * ‖v j‖ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (b j) p.le

theorem eigen_lower (ha : 0 ≤ α) (h : Localized α M (complexKernel H))
    (l : Lower H a) (t : ℝ) (s : (symbol (complexKernel H) t).IsHermitian) (i : I) :
    a ≤ s.eigenvalues i := by
  have p := l.symbol_bound ha h t (s.eigenvectorBasis i)
  rw [← EuclideanSpace.norm_sq_eq,s.eigenvectorBasis.orthonormal.norm_eq_one,
    one_pow,mul_one] at p
  rw [s.eigenvalues_eq]
  exact p

/-- The bound is uniform in the paired clock, the closing twist and the
number of free labels. No limiting choice of rational frequencies is needed. -/
theorem fiber (ha : 0 < α) (h : Localized α M (complexKernel H))
    (s : ∀ m, (H (-m))ᵀ = H m) (p : 0 < a) (l : Lower H a) :
    Fiber α M a (max a M) (complexKernel H) where
  decay := ha
  localize := h
  gap := p
  bounds := le_max_left ..
  symmetry := hermitian s
  window t i := ⟨eigen_lower ha.le h l t (hermitian s t) i,
    (eigen_upper (hermitian s t) (row ha.le h t) i).trans (le_max_right ..)⟩

end KSVacuum.CircleLog.Probe
