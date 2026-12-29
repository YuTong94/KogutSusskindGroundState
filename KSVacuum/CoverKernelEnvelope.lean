import KSVacuum.CoverKernelPhysicalCost
import KSVacuum.CoverKernelReadJet
import KSVacuum.CoverKernelRadii

/-!
# Marked slot bounds without a volume factor
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Physical
open KSVacuum.Haar KSVacuum.Haar.Forest KSVacuum.Haar.Forest.Rect
open TreeChart TreeChart.Series
open KSVacuum.Uneven.Slab.Elliptic.Exhaustion
open Energy (Lattice)
open Sheets
variable {N M T k d r : ℕ} {α C D R : ℝ}

variable {n m l : ℕ} (P : Mesh k N M T n m l)

variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

open Coordinates
variable (x : Vert N M T) (s : Slots d)

theorem support_price (a : 0 < α) :
    (Fintype.card (Fin 2 → Support P x s) : ℝ) ≤
      factor k α * exp (α/4 * reach (TreeChart.root x) s) := by
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have z : 0 ≤ varCost k := by unfold varCost; positivity
  have t : (Fintype.card (Support P x s):ℝ) ≤
      24 * varCost k * (reach (TreeChart.root x) s + 1 : ℝ)^3 :=
    count_inputs (count_vars P) z _ _
  refine (pow_le_pow_left₀ (by positivity) t _).trans ?_
  rw [mul_pow,← pow_mul]
  have b := Jets.power_bound (show 0 < α/4 by positivity) 6 _ (Nat.cast_nonneg (reach (TreeChart.root x) s))
  exact (mul_le_mul_of_nonneg_left b (sq_nonneg (24*varCost k))).trans_eq
    (by rw [factor,mul_assoc])

variable {W : ∀ e, (Vars P e → ℝ) → GroupQ} (A : Coefficient d)
    (u : P.Scalar → ℝ) (i : P.Scalar)
    (h : ∀ e, Jets.Link 2 (W e) D) (b : Jets.LogBound 2 C) (a : 0 < α)
include h b a

theorem root_price :
    Sheets.price P.location (rate k α) (labels (free P) (TreeChart.root x) s)
      (localTerm W A (TreeChart.root x) s) u i ≤
      exp (-rate k α * P.siteDist (P.parentCell x) i) *
      majorant k α (Jets.price 2 d 2 C D (α/2)) *
      (Series.weight α (TreeChart.root x) s * |A (TreeChart.root x) s|) := by
  have z := Jets.price_nonneg (d:=d) b (half_pos a) (h (project 0 0 0 (TreeChart.root x),0)).scale 2
  rw [Sheets.price,Fintype.sum_unique]
  refine le_trans ?_ (charged_total (D:=A (TreeChart.root x) s)
    (s:=P.siteDist (P.parentCell x) i) z (support_price P x s a))
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun j _ => ?_
  unfold charge
  split
  next e =>
      have q := local_distance P x s (j 1)
      change (lifted P x s (j 1)).1 = i at e
      rw [e] at q
      have t := local_bound (TreeChart.root x) s h b (half_pos a) A () 2 le_rfl
        (sample (labels (free P) (TreeChart.root x) s ()) u)
      exact charged_entry a q (pair_distance P x s (j 1) (j 0)) z ((entry_le j).trans t)
  positivity

end Physical

end KSVacuum.Hessian.Cover
