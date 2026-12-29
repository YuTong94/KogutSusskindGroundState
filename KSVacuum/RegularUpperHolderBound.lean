import KSVacuum.RegularUpperHolderInterpolation
import KSVacuum.RegularUpperHolderFactor
import Mathlib.Tactic.Choose

/-!
# Trace Hölder for finite matrices given analytic factors
-/

noncomputable section
open Filter Topology Real Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace Schatten
variable {I : Type} [Fintype I] [DecidableEq I]

variable {n : ℕ}

theorem scalar_chain (r : Fin n → ℂ) (A : Fin n → Mat I) :
    (List.ofFn fun i => r i • A i).prod =
      (∏ i, r i) • (List.ofFn A).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons,Fin.prod_univ_succ,
      ih (fun i => r i.succ) (fun i => A i.succ),Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem trace_holder {A : Fin n → Mat I} {t b : Fin n → ℝ}
    (a : ∀ i, Factor (A i) (t i) (b i)) (p : ∀ i, 0 ≤ t i) (s : ∑ i, t i = 1) :
    ‖(List.ofFn A).prod.trace‖ ≤ ∏ i, b i := by
  unfold Factor at a
  choose r f u v e using a
  have h := normalized_trace f (fun i => (t i : ℂ))
    (fun i => by simpa using p i) (by simpa using s)
  rw [funext e,scalar_chain (fun i => (r i : ℂ)) (fun i => (f i).val (t i)),
    Matrix.trace_smul,smul_eq_mul,norm_mul,norm_prod]
  refine (mul_le_of_le_one_right (by positivity) h).trans ?_
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (u i)]
  exact v i

end Schatten

end KSVacuum.Haar.Forest.Rect.Mesh
