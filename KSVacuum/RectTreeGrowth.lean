import KSVacuum.RectTreeCover

/-!
# Linear growth of the actual tree potential and cancellation in every assigned cover cell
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
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
open Energy (Lattice)
variable (v u : Energy.Lattice) (e : Index) (a : Fin 3)
variable [NeZero N] [NeZero M] [NeZero T]

theorem lifted_bounded : BoundedData (lifted A a) := by
  refine ⟨2*‖A‖,by positivity,fun j => ?_⟩
  rw [lifted,Complex.norm_real]
  exact (colour_bound _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (by norm_num))

theorem psi_growth : PolynomialGrowth (psi v A a) := by
  refine ⟨1,6 * (1+(steps v:ℝ))*‖A‖,by positivity,fun u => ?_⟩
  rw [psi,Complex.norm_real,pow_one]
  refine (colour_bound _ _).trans ?_
  have q := potential_bound (project N M T v) (displace v u) (A := A) (norm_le_pi_norm A)
  have p : (length (displace v u):ℝ) ≤ 3 * ((steps v:ℝ)+steps u) := by
    exact_mod_cast (show length (displace v u) ≤ 3*(steps v + steps u) by
      change (u.2.1-v.2.1).natAbs+(u.2.2-v.2.2).natAbs+(u.1-v.1).natAbs ≤ _
      unfold steps
      omega)
  have b : 2 * (length (displace v u):ℝ) ≤
      6 * (1+(steps v:ℝ))*(1+(steps u:ℝ)) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (steps v)) (Nat.cast_nonneg (steps u))]
  refine (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right b (norm_nonneg _)).trans_eq (mul_right_comm ..)

variable {g f : Uneven.AxisMap k} {c γ J K : ℝ} {D : Responses g f c}

theorem unchanged (s : Assignment D γ J K) (p : 0 < γ) :
    D.value v (reading v A a) = D.value v (lifted A a) := by
  rw [linear_relation]
  exact s.tree_value p (lifted_bounded _) (psi_growth _ _) v

end KSVacuum.Haar.Forest.Rect.TreeChart
