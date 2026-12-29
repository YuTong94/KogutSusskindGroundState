import KSVacuum.RegularActionLocal
import KSVacuum.RectTensorList

/-!
# Reserving two local curvature factors in each classical monomial
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction

open Atlas Finset Real
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {N M T : ℕ} (U : Edge N M T → GroupQ)
  (v y : Energy.Lattice) (e : Index) (i a : Fin 3)
variable {r R : ℕ} {δ C : ℝ}
variable {k : ℕ} {g f : Uneven.AxisMap k} {c γ J K : ℝ} {D : Responses g f c}
open Series
variable {d : ℕ} {α : ℝ} (I : Slots d)
  {F : Coefficient d} {G : Entries}
variable [NeZero N] [NeZero M] [NeZero T]
variable (p : 0 < α) (b : Curvature U δ) (l : 2 ≤ d) (s : Controlled F α C)

omit [NeZero N] [NeZero M] [NeZero T] in
theorem monomial_local (m : 0 ≤ δ)
    (h : Folding.LocalBound U (project N M T v) (reach v I) δ) (p : 0 < α) :
    |monomial v U I| ≤ Series.cost α d * δ^d * weight α v I := by
  have w := logCost_pos
  rw [monomial,Finset.abs_prod]
  have q (i : Fin d) :
      |Series.component v U (I i)| ≤ logCost * (2*reach v I*δ) := by
    rw [Series.component,← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans (path _ _ _ _ (within v I i).1 h m)
  calc
    _ ≤ ∏ _ : Fin d, logCost * (2*reach v I*δ) :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => q i)
    _ = (2*logCost)^d * δ^d * (reach v I:ℝ)^d := by
      rw [prod_const,card_univ,Fintype.card_fin,← mul_pow,← mul_pow]
      ring
    _ ≤ (2*logCost)^d * δ^d * ((d.factorial / α^d) * exp (α * reach v I)) :=
      mul_le_mul_of_nonneg_left (polynomial_exp p _ (Nat.cast_nonneg _)) (by positivity)
    _ = _ := by unfold Series.cost weight; ring

include p b l

theorem local_power (r : ℕ) :
    localSize U (project N M T v) δ r ^ d ≤
      δ^(d-2) * (exp (α*r) * envelope U (project N M T v) α) := by
  conv_lhs => rw [← Nat.sub_add_cancel l,pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (localSize_nonneg _ _ b.nonneg) (localSize_le ..) _)
    (localSize_sq _ _ p b.nonneg _) (sq_nonneg _) (pow_nonneg b.nonneg _)

theorem product_reserve :
    |monomial v U I| ≤ Series.cost (α/2) d * δ^(d-2) *
      envelope U (project N M T v) (α/2) * weight α v I := by
  have h := half_pos p
  refine (monomial_local U v I (localSize_nonneg U _ b.nonneg)
    (localSize_bound U _ b) h).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (local_power U v h b l (reach v I)) (Series.cost_pos h).le)
    (exp_pos _).le).trans_eq ?_
  have w : weight α v I = weight (α/2) v I * weight (α/2) v I := by
    rw [weight,weight,← exp_add]
    congr 1
    ring
  rw [w,weight]
  ring

end KSVacuum.Haar.Forest.Rect.TreeChart.RegularAction
