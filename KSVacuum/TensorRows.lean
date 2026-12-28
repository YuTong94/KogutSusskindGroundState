import KSVacuum.TensorLegs

/-!
# A row bound for the k-fold substitution, uniform in truncation size

The hypothesis is on one linear tree circulation at a time. The full
ancestor factor is used once, regardless of the number of intermediate grids.
-/

noncomputable section
open Finset Real
namespace KSVacuum.Local

variable {i j k m n r : ℕ} {p α C : ℝ}
open scoped Classical
variable {A B H X Y Z : Type}
variable [Fintype B] {d : A → ℕ} {D : B → ℕ} {L : A → B → ℝ}

def amplitude (C p : ℝ) := C * (1+log p) / p^2

theorem amp_nonneg (hC : 0 ≤ C) (hp : 2 ≤ p) : 0 ≤ amplitude C p :=
  div_nonneg (mul_nonneg hC (by linarith [log_nonneg (by linarith : 1 ≤ p)])) (sq_nonneg _)

structure Rows (C α p : ℝ) (d : A → ℕ) (D : B → ℕ) (L : A → B → ℝ) : Prop where
  plain : ∀ a, (∑ b, |L a b|) ≤ amplitude C p * (1+(d a:ℝ))^2
  rich : ∀ a, (∑ b, exp (α * D b) * |L a b|) ≤
    exp (α*d a/p) * (amplitude C p * (1+(d a:ℝ))^2)

def kernel (L : A → B → ℝ) (u : Legs A k) (v : Legs B k) := ∏ i, L (u i) (v i)

def rowCost (α : ℝ) (k : ℕ) := (k:ℝ)*cost (α/2) (2*k)

theorem rowCost_nonneg (h : 0 < α) (k : ℕ) : 0 ≤ rowCost α k :=
  mul_nonneg (Nat.cast_nonneg _) (cost_pos (by positivity) _).le

theorem Rows.tensor (R : Rows C α p d D L) (hC : 0 ≤ C) (h : 0 < α)
    (hp : 2 ≤ p) (hk : 0 < k) (u : Legs A k) :
    ∑ v : Legs B k, weight α D v * |kernel L u v| ≤
      rowCost α k * (amplitude C p)^k * weight α d u := by
  let x := (radius d u:ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have a (i : Fin k) : (d (u i):ℝ) ≤ x := Nat.cast_le.mpr (radial d u i)
  have b := amp_nonneg hC hp
  have e (i : Fin k) : ∑ v, |L (u i) v| ≤ amplitude C p * (1+x)^2 := by
    apply (R.plain _).trans
    gcongr
    exact a i
  have l (i : Fin k) : ∑ v, exp (α*D v) * |L (u i) v| ≤
      exp (α*x/p) * (amplitude C p * (1+x)^2) := by
    apply (R.rich _).trans
    have : 0 < p := by linarith
    gcongr <;> exact a i
  simp only [kernel,abs_prod]
  apply (legs hk D (fun i => L (u i)) e l).trans
  rw [mul_pow]
  have t := mul_le_mul_of_nonneg_left (absorb h hp k hx)
    (show 0 ≤ (k:ℝ) * (amplitude C p)^k by positivity)
  unfold rowCost weight
  change _ ≤ _ * exp (α*x)
  convert t using 1 <;> ring

end KSVacuum.Local
