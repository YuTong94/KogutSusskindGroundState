import KSVacuum.RectTreeLinear

/-!
# Uniform linear growth of the additive potential on the periodic extension
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart

open Atlas Linearized Multiplicative
variable {k n m l r N M T : ℕ}
  (x : Vert N M T) (z : Fin 3 → ℤ) (i : Fin 3)
  {U : ℝ → Edge N M T → GroupQ} {A : Edge N M T → ℍ}
  (h : Tangent U A)
variable {K : ℝ} (p : ∀ e, ‖A e‖ ≤ K)

include p

theorem segment_bound (d : ℕ) : ‖(segment (linear A) x i d).toAdd‖ ≤ d*K := by
  induction d generalizing x with
  | zero => simp [segment]
  | succ d ih =>
    rw [segment,toAdd_mul,Nat.cast_succ,add_mul,one_mul,add_comm _ K]
    exact (norm_add_le ..).trans (add_le_add (p _) (ih _))

theorem walk_bound (d : ℤ) : ‖(walk (linear A) x i d).toAdd‖ ≤ d.natAbs*K := by
  cases d
  · exact segment_bound _ _ p _
  rw [walk,toAdd_inv,norm_neg]
  exact segment_bound _ _ p _

def length (z : Fin 3 → ℤ) := (z 0).natAbs + (z 1).natAbs + (z 2).natAbs

theorem potential_bound : ‖potential x z A‖ ≤ length z * K := by
  rw [potential,connector,toAdd_mul,length,Nat.cast_add,Nat.cast_add,add_mul,add_mul]
  exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add
    (walk_bound _ _ p _) (walk_bound _ _ p _))) (walk_bound _ _ p _))

omit p in
theorem colour_bound (q : ℍ) (i : Fin 3) : ‖colour q i‖ ≤ 2*‖q‖ := by
  have w := Quadrature.Hopf.norm_components q
  have e : ![q.imI,q.imJ,q.imK] i ^ 2 ≤ ‖q‖^2 := by
    rw [w]
    fin_cases i <;> simp <;> nlinarith [sq_nonneg q.re,sq_nonneg q.imI,
      sq_nonneg q.imJ,sq_nonneg q.imK]
  rw [colour,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (le_of_sq_le_sq (by rwa [sq_abs]) (norm_nonneg _)) (by norm_num)

end KSVacuum.Haar.Forest.Rect.TreeChart
