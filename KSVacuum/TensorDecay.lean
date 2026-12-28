import KSVacuum.TensorEstimate

/-!
# The bound C p^(4−j−2k) (1+log p)^k for a diagonal map
-/

noncomputable section
open Finset Real
namespace KSVacuum.Local

variable {i j k m n r : ℕ} {p α C : ℝ}
open scoped Classical
variable {A B H X Y Z : Type}

variable {U V W : Level}

def decayCost (C α : ℝ) (k : ℕ) := rowCost α k * C^(k+1)

theorem decayCost_nonneg (hC : 0 ≤ C) (ha : 0 < α) (k : ℕ) : 0 ≤ decayCost C α k :=
  mul_nonneg (rowCost_nonneg ha _) (by positivity)

theorem balance (j k : ℕ) (b : ℝ) (hp : 0 < p) :
    p / p^j * (C*p^3 * (rowCost α k * amplitude C p ^ k * b)) =
      decayCost C α k * factor j k p * b := by
  unfold decayCost factor amplitude
  rw [div_pow,mul_pow,← pow_mul,pow_add]
  field_simp
  ring

namespace Transfer
variable {T : Transfer U V} {F : Tensor U k} {b : ℝ}

theorem Control.decay (h : T.Control C α) (hC : 0 ≤ C) (ha : 0 < α) (hk : 0 < k)
    (hb : 0 ≤ b) (l : Bounded α F b) (j : ℕ) :
    Bounded α (T.diag j k F) (decayCost C α k * factor j k T.pitch * b) := by
  intro y
  have hp : 0 < T.pitch := by linarith [h.large]
  have e := rowCost_nonneg ha k
  have t := amp_nonneg hC h.large
  rw [← balance _ _ _ hp]
  apply (h.parent hC ha hk F j y).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _ ∈ T.children y, rowCost α k * amplitude C T.pitch ^ k * b :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (l x) (by positivity)
    _ = ((T.children y).card:ℝ) * (rowCost α k * amplitude C T.pitch ^ k * b) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (h.count y) (by positivity)

theorem Control.rate (h : T.Control C α) (hC : 0 ≤ C) (ha : 0 < α)
    (hb : 0 ≤ b) (l : Bounded α F b) (q : Listed j k) (v : (j,k) ≠ (0,2))
    (hp : 2^n ≤ T.pitch) :
    Bounded α (T.diag j k F) (decayCost C α k * cost (1/2) k * (3/4)^n * b) := by
  apply (h.decay hC ha (lt_of_lt_of_le (by decide : 0 < 2) q.1) hb l j).mono
  rw [mul_assoc (decayCost C α k) (cost _ _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (geometric q v hp)
    (decayCost_nonneg hC ha k)) hb

end Transfer
end KSVacuum.Local
