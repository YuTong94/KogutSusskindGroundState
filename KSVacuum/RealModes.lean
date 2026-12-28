import KSVacuum.GroundMean
import KSVacuum.KernelRows

/-!
# Real orthonormal modes of the physical Hamiltonian
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Transfer

variable {N m : ℕ} (p : Problem N m) {t : ℝ}

abbrev RealSpace (N : ℕ) := Transfer.Space (law N)

def includeReal (N : ℕ) : RealSpace N →L[ℝ] Hilbert N :=
  ContinuousLinearMap.compLpL 2 _ Complex.ofRealCLM

def realPart (N : ℕ) : Hilbert N →L[ℝ] RealSpace N :=
  ContinuousLinearMap.compLpL 2 _ Complex.reCLM

theorem real_value (v : RealSpace N) :
    ∀ᵐ U ∂law N, includeReal N v U = (v U:ℂ) :=
  Complex.ofRealCLM.coeFn_compLp v

theorem real_pair (v w : RealSpace N) :
    ⟪includeReal N v,includeReal N w⟫_ℂ = (⟪v,w⟫_ℝ:ℂ) := by
  rw [L2.inner_def,L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [real_value v,real_value w] with U a b
  simp [RCLike.inner_apply,a,b,mul_comm]

theorem real_norm (v : RealSpace N) : ‖includeReal N v‖ = ‖v‖ := by
  have h := real_pair v v
  rw [inner_self_eq_norm_sq_to_K,real_inner_self_eq_norm_sq] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply Complex.ofReal_injective
  simpa using h

theorem real_injective : Function.Injective (includeReal N) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  exact norm_eq_zero.mp (by rw [← real_norm,hv,norm_zero])

theorem IsReal.recover {hn : 0 < N} {j : Sector} {v : States hn j} (e : IsReal v) :
    includeReal N (realPart N v.val) = v.val := by
  apply Lp.ext
  have t : ∀ᵐ U ∂law N, realPart N v.val U = (v.val U).re :=
    Complex.reCLM.coeFn_compLp v.val
  filter_upwards [real_value (realPart N v.val),t,e] with U a b c
  rw [a,b,Complex.conj_eq_iff_re.mp c]

namespace Problem

def basisReal (i : ℕ) := realPart N (p.vector i).val

theorem basis_include (i : ℕ) : includeReal N (p.basisReal i) = (p.vector i).val :=
  (p.real_vector i).recover

theorem basis_coefficient (i : ℕ) (w : RealSpace N) :
    ⟪(p.vector i).val,includeReal N w⟫_ℂ = (⟪p.basisReal i,w⟫_ℝ:ℂ) := by
  rw [← p.basis_include i,real_pair]

theorem basis_orth : Orthonormal ℝ p.basisReal := by
  apply orthonormal_iff_ite.mpr
  intro i j
  apply Complex.ofReal_injective
  rw [← real_pair,p.basis_include,p.basis_include]
  change ⟪p.vector i,p.vector j⟫_ℂ = _
  simp [orthonormal_iff_ite.mp p.orth,apply_ite]

end Problem
end KSVacuum.Physical
