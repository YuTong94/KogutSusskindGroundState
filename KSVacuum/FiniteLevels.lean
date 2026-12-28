import KSVacuum.VariationalGap
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Variational levels of a finite Hermitian operator

The eigenspaces need not be one-dimensional. We explicitly take the
last two indices in the decreasing order used by the spectral theorem.
-/

noncomputable section
open Module Finset
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Variational
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {T : E →ₗ[ℂ] E} {Q : E → ℝ} {n : ℕ}

theorem expansion (h : T.IsSymmetric) (hn : finrank ℂ E = n) (u : E) :
    (⟪u,T u⟫_ℂ).re = ∑ i, h.eigenvalues hn i * ‖⟪h.eigenvectorBasis hn i,u⟫_ℂ‖^2 := by
  let b := h.eigenvectorBasis hn
  rw [← b.sum_inner_mul_inner,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← h,show T (b i) = (h.eigenvalues hn i:ℂ) • b i from h.apply_eigenvectorBasis hn i,
    inner_smul_left,Complex.conj_ofReal,← inner_conj_symm u (b i),mul_left_comm,
    RCLike.conj_mul]
  change ((h.eigenvalues hn i:ℂ) * (‖⟪b i,u⟫_ℂ‖:ℂ)^2).re = _
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

def finiteSpectrum (h : T.IsSymmetric) (hn : finrank ℂ E = n)
    (hq : ∀ v, Q v = (⟪v,T v⟫_ℂ).re) : SpectralForm E Q (h.eigenvalues hn) where
  v := h.eigenvectorBasis hn
  orth := (h.eigenvectorBasis hn).orthonormal
  norm v := by
    rw [← (h.eigenvectorBasis hn).sum_sq_norm_inner_right v]
    exact hasSum_fintype _
  energy v := by
    rw [hq,expansion h hn]
    exact hasSum_fintype _

theorem finite_levels (h : T.IsSymmetric) (hn : 2 ≤ finrank ℂ E)
    (hq : ∀ v, Q v = (⟪v,T v⟫_ℂ).re) :
    ∃ p : TwoLevels E (first Q) (second Q), p.form = Q ∧
      T p.ground = (first Q:ℂ) • p.ground ∧ T p.excited = (second Q:ℂ) • p.excited := by
  let n := finrank ℂ E
  let i : Fin n := ⟨n-1,by unfold n; omega⟩
  let j : Fin n := ⟨n-2,by unfold n; omega⟩
  have hji : j < i := by change n-2 < n-1; unfold n; omega
  have hne (k : Fin n) (hk : k ≠ i) : k ≤ j := by
    have h₀ : k.val ≠ n-1 := fun e => hk (Fin.ext e)
    change k.val ≤ n-2
    omega
  let p := (finiteSpectrum h (show finrank ℂ E = n from rfl) hq).levels hji.ne'
    (h.eigenvalues_antitone rfl hji.le) (fun k hk => h.eigenvalues_antitone rfl (hne k hk))
  have e : first Q = h.eigenvalues (show finrank ℂ E = n from rfl) i := (levels p).1
  have f : second Q = h.eigenvalues (show finrank ℂ E = n from rfl) j := (levels p).2
  rw [e,f]
  exact ⟨p,rfl,h.apply_eigenvectorBasis rfl i,h.apply_eigenvectorBasis rfl j⟩

end KSVacuum.Variational
