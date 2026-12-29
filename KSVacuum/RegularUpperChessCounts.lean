import KSVacuum.RegularUpperChessMean
import KSVacuum.RegularUpperChessLaw

/-!
# Selected tiles and a single exceptional block in a geometric mean
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Chess
variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
  {f g : I → ℝ} {A B Z : ℝ}

theorem selected [Nonempty I] (S : Finset I) (h : ∀ i, 0 ≤ f i)
    (p : 0 ≤ A) (u : ∀ i ∈ S, f i ≤ A ^ Fintype.card I) (v : ∀ i ∉ S, f i ≤ 1) :
    mean f ≤ A ^ S.card := by
  have e : (A ^ Fintype.card I) ^ (1/(Fintype.card I:ℝ)) = A := by
    simpa only [Nat.cast_one,pow_one] using
      RepeatedArray.repeated_power p (Fintype.card_pos (α := I)) 1
  rw [mean,← prod_mul_prod_compl S]
  refine (mul_le_of_le_one_right (prod_nonneg (fun i _ => rpow_nonneg (h i) _)) ?_).trans ?_
  · refine prod_le_one₀ (fun i _ => rpow_nonneg (h i) _) ?_
    exact fun i hi => Real.rpow_le_one (h i) (v i (mem_compl.mp hi)) (by positivity)
  rw [← prod_const]
  exact prod_le_prod₀ (fun i _ => rpow_nonneg (h i) _)
    (fun i hi => (rpow_le_rpow (h i) (u i hi) (by positivity)).trans_eq e)

theorem exceptional (v : I) (h : ∀ i, 0 ≤ f i) (p : 0 ≤ A) (u : ∀ i, i ≠ v → f i ≤ A) :
    mean f ≤ A ^ (1 - 1/(Fintype.card I:ℝ)) * f v ^ (1/(Fintype.card I:ℝ)) := by
  have n : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨v⟩
  rw [mean,← prod_erase_mul _ _ (mem_univ v)]
  refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (h v) _)
  refine (prod_le_prod₀ (fun i _ => rpow_nonneg (h i) (1/(Fintype.card I:ℝ)))
    (fun i hi => rpow_le_rpow (h i) (u i (mem_erase.mp hi).1) (by positivity))).trans_eq ?_
  rw [prod_const,card_erase_of_mem (mem_univ v),card_univ,← rpow_mul_natCast p,
    Nat.cast_sub n,Nat.cast_one]
  congr 1
  field_simp

end MicroSlice.Chess

end KSVacuum.Haar.Forest.Rect.Mesh
