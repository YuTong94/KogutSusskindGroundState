import KSVacuum.TensorLevel

/-!
# Weighted row summation for one ancestor root
-/

noncomputable section
open Finset Real
namespace KSVacuum.Local

variable {i j k m n r : ℕ} {p α C : ℝ}
open scoped Classical
variable {A B H X Y Z : Type}

variable {U V W : Level}

theorem weighted_sum [Fintype A] (s : Finset X) (f : X → A → ℝ) (w : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) :
    ∑ a, w a * |∑ x ∈ s, f x a| ≤ ∑ x ∈ s, ∑ a, w a * |f x a| := by
  rw [sum_comm (s:=s)]
  apply sum_le_sum
  intro a _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (hw a)

namespace Transfer
variable {T : Transfer U V} {F : Tensor U k}

theorem Control.child (h : T.Control C α) (hC : 0 ≤ C) (ha : 0 < α) (hk : 0 < k)
    (F : Tensor U k) {x : U.roots} {y : V.roots} (hx : x ∈ T.children y) :
    (∑ v : Legs V.links k, weight α (V.dist y) v *
      |∑ u, F x u * kernel (T.lift x) u v|) ≤
      rowCost α k * (amplitude C T.pitch)^k * size α F x := by
  have e := (mem_filter.mp hx).2
  subst y
  apply (weighted_sum univ (fun u v => F x u * kernel (T.lift x) u v) _
    (fun _ => (weight_pos _ _ _).le)).trans
  rw [size,mul_sum]
  apply sum_le_sum
  intro u _
  have b := (h.rows x).tensor hC ha h.large hk u
  calc
    _ = |F x u| * ∑ v, weight α (V.dist (T.parent x)) v * |kernel (T.lift x) u v| := by
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      rw [abs_mul]
      ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left b (abs_nonneg (F x u)) using 1
      ring

theorem Control.parent (h : T.Control C α) (hC : 0 ≤ C) (ha : 0 < α) (hk : 0 < k)
    (F : Tensor U k) (j : ℕ) (y : V.roots) :
    size α (T.diag j k F) y ≤ T.pitch / T.pitch^j *
      ∑ x ∈ T.children y, rowCost α k * (amplitude C T.pitch)^k * size α F x := by
  have hp : 0 < T.pitch := by linarith [h.large]
  let f := fun x v => ∑ u, F x u * kernel (T.lift x) u v
  have a := weighted_sum (T.children y) f (weight α (V.dist y)) (fun _ => (weight_pos _ _ _).le)
  have b := a.trans (sum_le_sum (fun _ hx => h.child hC ha hk F hx))
  apply le_trans _ (mul_le_mul_of_nonneg_left b (by positivity))
  rw [size,mul_sum]
  apply sum_le_sum
  intro v _
  change _ * |T.pitch / T.pitch^j * ∑ x ∈ T.children y, f x v| ≤ _
  rw [abs_mul,abs_of_pos (by positivity : 0 < T.pitch / T.pitch^j)]
  exact (mul_left_comm _ _ _).le

end Transfer
end KSVacuum.Local
