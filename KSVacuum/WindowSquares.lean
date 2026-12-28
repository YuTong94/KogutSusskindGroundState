import KSVacuum.HessianMetric

/-!
# Normalizing nonnegative windows without translation invariance
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
variable {R : ℝ} {w : J → I → ℝ}

def mass (w : J → I → ℝ) (i : I) := ∑ u, w u i ^ 2

def normalize (w : J → I → ℝ) (u : J) (i : I) := w u i / √(mass w i)

def variation (w : J → I → ℝ) (i j : I) := ∑ u, (w u i - w u j)^2

omit [Fintype I] in
theorem normalized {i : I} (h : 0 < mass w i) : mass (normalize w) i = 1 := by
  simp only [mass,normalize,div_pow,← sum_div]
  change mass w i / (√(mass w i))^2 = 1
  rw [sq_sqrt h.le,div_self h.ne']

omit [Fintype I] in
theorem variation_eq (w : J → I → ℝ) (i j : I) :
    variation w i j = mass w i + mass w j - 2*∑ u, w u i * w u j := by
  rw [variation,mass,mass,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun u _ => by ring

omit [Fintype I] in
theorem normalized_variation (hw : ∀ u i, 0 ≤ w u i) (h : ∀ i, 0 < mass w i) (i j : I) :
    (mass w i + mass w j) * variation (normalize w) i j ≤ 2 * variation w i j := by
  have e : ∑ u, normalize w u i * normalize w u j =
      (∑ u, w u i * w u j) / (√(mass w i) * √(mass w j)) := by
    simp only [normalize,div_mul_div_comm,← sum_div]
  have p := sqrt_pos.mpr (h i)
  have q := sqrt_pos.mpr (h j)
  have l : 2 * (√(mass w i)*√(mass w j)) ≤ mass w i + mass w j := by
    nlinarith [sq_nonneg (√(mass w i) - √(mass w j)),sq_sqrt (h i).le,sq_sqrt (h j).le]
  have z : 0 ≤ ∑ u, w u i * w u j := sum_nonneg fun _ _ => mul_nonneg (hw _ _) (hw _ _)
  have v := mul_le_mul_of_nonneg_right l
    (show 0 ≤ (∑ u, w u i * w u j)/(√(mass w i)*√(mass w j)) by positivity)
  rw [mul_assoc,mul_div_cancel₀ _ (by positivity : √(mass w i)*√(mass w j) ≠ 0)] at v
  rw [variation_eq,variation_eq,normalized (h i),normalized (h j),e]
  linarith

end KSVacuum.Hessian
