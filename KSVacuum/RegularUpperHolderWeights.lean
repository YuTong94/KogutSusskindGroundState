import KSVacuum.RegularUpperHolderFactor
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Trace factors from nonnegative diagonal weights
-/

noncomputable section
open Filter Topology Real Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace Schatten
variable {I : Type} [Fintype I] [DecidableEq I]

variable {t p q : ℝ}

theorem diag_power (x : I → ℝ) (h : ∀ i, 0 ≤ x i) (u : 0 < t) :
    Factor (diagonal fun i => ((x i ^ t : ℝ) : ℂ)) t ((∑ i, x i) ^ t) := by
  let S := ∑ i, x i
  let y (i : I) := x i / S
  have s : 0 ≤ S := sum_nonneg fun i _ => h i
  have d (i : I) : 0 ≤ y i := div_nonneg (h i) s
  have k : ∑ i, y i ≤ 1 := by
    unfold y
    rw [← sum_div]
    exact div_self_le_one S
  have r (i : I) : S * y i = x i := by
    rcases s.eq_or_lt with e|e
    · have a : x i ≤ S := single_le_sum (fun j _ => h j) (mem_univ i)
      rw [← e,zero_mul]
      exact (h i).antisymm (a.trans_eq e.symm)
    exact mul_div_cancel₀ _ e.ne'
  refine ⟨S ^ t,diagCurve y d k,rpow_nonneg s _,le_rfl,?_⟩
  simp only [diagCurve,← Matrix.diagonal_smul]
  apply congrArg Matrix.diagonal
  funext i
  rw [Pi.smul_apply,smul_eq_mul,magnitude_real (d i) u,← Complex.ofReal_mul,
    ← mul_rpow s (d i),r]

theorem diag_holder (x : I → ℝ) (h : ∀ i, 0 ≤ x i) (u : 0 < p) :
    Factor (diagonal fun i => (x i : ℂ)) (1/p) ((∑ i, x i ^ p) ^ (1/p)) := by
  have e := diag_power (fun i => x i ^ p) (fun i => rpow_nonneg (h i) p) (one_div_pos.mpr u)
  have w (i : I) : (x i ^ p) ^ (1/p) = x i := by
    rw [one_div,rpow_rpow_inv (h i) u.ne']
  simpa only [w] using e

theorem diag_compare (x : I → ℝ) (h : ∀ i, 0 ≤ x i) (u : 0 < q) (v : q ≤ p) :
    Factor (diagonal fun i => (x i : ℂ)) (1/p) ((∑ i, x i ^ q) ^ (1/q)) :=
  (diag_holder x h (u.trans_le v)).mono
    (Real.rpow_sum_rpow_le univ (fun i _ => h i) u v)

end Schatten

end KSVacuum.Haar.Forest.Rect.Mesh
