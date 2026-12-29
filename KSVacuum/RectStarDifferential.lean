import KSVacuum.RectStarSystem

/-!
# Exact derivative of each normalized logarithmic output at flat input
-/

noncomputable section
open Filter Topology NormedSpace
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.StarBlock

open Atlas QuotientVolume.Star
variable {k : ℕ}
variable (C : Coeff k) (Y : Angles) (j : Fin 6) (z : Sample k)

def tangentMean (k : ℕ) (j : Fin 6) : Angles →L[ℝ] Q :=
  avg (fun z : Sample k => embed.comp (column (input j z)))

theorem term_deriv :
    HasFDerivAt (fun y => contribution (1 : Coeff k) y j z)
      (embed.comp (column (input j z))) 0 := by
  have h : HasFDerivAt (fun a => exp (embed a)) embed (column (input j z) 0) := by
    rw [map_zero]
    exact exp_tangent
  simp only [contribution,Pi.one_apply,mul_one]
  exact h.comp _ (column (input j z)).hasFDerivAt

theorem mean_deriv :
    HasFDerivAt (fun y => mean (1 : Coeff k) y j) (tangentMean k j) 0 :=
  (HasFDerivAt.fun_sum (A := fun z y => contribution (1 : Coeff k) y j z)
    (A' := fun z => embed.comp (column (input j z))) (u := Finset.univ) (fun z _ =>
      term_deriv j z)).fun_const_smul (Fintype.card (Sample k):ℝ)⁻¹

theorem log_column_deriv (hk : 0 < k) :
    HasFDerivAt (fun y => localLog (mean (1 : Coeff k) y j))
      (unpack.comp (tangentMean k j)) 0 := by
  have h : HasFDerivAt localLog unpack (mean (1 : Coeff k) 0 j) := by
    rw [mean_flat j hk]
    exact log_deriv
  exact h.comp (f := fun y => mean (1 : Coeff k) y j) 0 (mean_deriv j)

theorem column_action (hk : 0 < k) (i : Fin 3) :
    unpack (tangentMean k j Y) i = response (k:ℝ)⁻¹ (Y i) j := by
  have h := chosen_response (Y i) hk (ports j)
  rw [Equiv.symm_apply_apply] at h
  rw [← h]
  simp only [tangentMean,avg,_root_.smul_apply,_root_.sum_apply,
    ContinuousLinearMap.comp_apply,map_smul,map_sum,unpack_embed,Pi.smul_apply,
    Finset.sum_apply,column_apply,input]

end KSVacuum.Haar.Forest.Rect.StarBlock
