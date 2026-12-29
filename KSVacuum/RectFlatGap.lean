import KSVacuum.RectFlatTotal

/-!
# Flat coercivity of the actual assigned quadratic form on the free variations
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas Folding
variable {k n m l r N M T : ℕ}
variable {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (x : Vert N M T) (i j : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T]
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid.Forms Fin.CommRing
variable (a : Fin 3) (τ u v : ℤ)
open Finset
variable {d X Y L : ℕ} [NeZero X] [NeZero Y] [NeZero L] {c C B α : ℝ}
  {g f : AxisMap d} (D : Columns g f T N M X Y c) (h : X ∣ L) (q : Y ∣ L)
  (tr : FaceBounds D h q C)
open Mesh
variable [NeZero n] [NeZero m] [NeZero l]
variable (P : Mesh k N M T n m l) (w : Window k) (Z : P.Residual → Color)
variable (fam : PeriodicGrid.Family g f N M X Y c B α) (hc : 0 < c) (b : scale c ≤ B)

def euclidean (Z : P.Residual → Color) := ∑ e, ∑ i, Z e i ^ 2

theorem euclidean_le : euclidean P Z ≤ 3 * ∑ e, ‖Z e‖^2 := by
  rw [euclidean,Finset.mul_sum]
  refine sum_le_sum fun e _ => ?_
  have h (i : Fin 3) : (Z e i)^2 ≤ ‖Z e‖^2 := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (Z e) i) 2
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    using sum_le_sum (s := Finset.univ) (fun i _ => h i)

def gapConstant (k : ℕ) (B : ℝ) := (3 * curlCost k * (384 * (8192*B)))⁻¹

theorem gapConstant_pos (k : ℕ) (hB : 0 < B) : 0 < gapConstant k B := by
  have := curlCost_pos k
  unfold gapConstant
  positivity

include fam hc b in
theorem flat_gap : gapConstant k B * euclidean P Z ≤ quad D h q (velocity P w Z) := by
  have p := (scale_pos hc).trans_le b
  have u := curlCost_pos k
  have r := trace_sum D h q (Columns.trace fam hc b D h q)
    (curve_tangent P w Z) hc (by positivity)
  rw [gapConstant,inv_mul_le_iff₀ (by positivity)]
  refine (euclidean_le P Z).trans ?_
  rw [mul_assoc _ (384 * (8192*B)), mul_assoc 3 (curlCost k)]
  exact mul_le_mul_of_nonneg_left ((coercivity P w Z).trans (mul_le_mul_of_nonneg_left r u.le))
    (by norm_num)

end KSVacuum.Haar.Forest.Rect.Linearized
