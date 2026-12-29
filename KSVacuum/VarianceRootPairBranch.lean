import KSVacuum.VarianceRootMotionJacobi
import KSVacuum.VarianceRootMotionAverage
import KSVacuum.VarianceRootBranches

/-!
# Motion of individual lower rows and diagonal colour blocks
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Perturbed.Radial
variable {I J : Type} [Fintype I] [DecidableEq I] {G : Hessian.Grid (I × Fin 3)}
  {a i : I × Fin 3} {α β γ η ξ c A B C D M L V R : ℝ} {S d n : ℕ}
  {x y z : Space I} {f g : Space I → ℝ}
  (p : 0 < ξ) (z₀ : PotentialPair G γ c M V d R L β B a S α A C f g)
  (pairs : ∀ i j : I × Fin 3, i.1 = j.1 → G.d i j = 0)
variable {F H : Space I → ℝ} {Y : ℝ} {ρ : J → I × Fin 3}
  {U W : J → Fields (I × Fin 3)}
  (l : α ≤ ξ/2) (e : 0 ≤ D)
  (t : ∀ j r, ∀ z ∈ closedBall 0 R, Test z 8 (attenuate G ξ (ρ j)) Y (U j r))
  (h : ∀ j r, ∀ z ∈ closedBall 0 R, |U j r z - W j r z| ≤ D * depthWeight G α a S (ρ j))


def diagonalMotionRate (V γ c M β B R α : ℝ) (d : ℕ) :=
  diagonalChangeRate V γ c (2*M) (β/2) (2*B) (R/2) α d

def diagonalMotion (V γ c M β B R A C : ℝ) (d : ℕ) :=
  3 * diagonalChange V γ c (2*M) (β/2) (2*B) (R/2) (averageChange V β B A C d) d

def branchMotionRate (V γ c M β B R α : ℝ) (d : ℕ) :=
  min α (diagonalMotionRate V γ c M β B R α d)

def branchMotionCost (V γ c M β B R A C ξ Y D : ℝ) (d : ℕ) :=
  max (Y * price V ξ d * A + D) |diagonalMotion V γ c M β B R A C d|

attribute [local irreducible] diagonalChange diagonalChangeRate averageChange

theorem depth_equal {I : Type} {G : Hessian.Grid I} {i j : I} (u : G.d i j = 0) (a : I)
    (α : ℝ) (S : ℕ) : depthWeight G α a S i = depthWeight G α a S j := by
  have z : G.dist a i = G.dist a j := by
    have y : G.d a i = G.d a j := by linarith [G.tri a i j,G.tri a j i,G.flip j i]
    unfold Hessian.Grid.d at y
    exact_mod_cast y
  rw [depthWeight,depthWeight,z]

namespace PotentialPair
include z₀

omit [DecidableEq I] in
theorem branch_rate : 0 < branchMotionRate V γ c M β B R α d :=
  lt_min z₀.exponent z₀.charts.diagonal_rate

include p l in
omit [DecidableEq I] in
theorem lower_change (hx : x ∈ closedBall 0 (R/2))
    (u : ∀ z ∈ closedBall 0 R, Test z 8 (attenuate G ξ i) Y F)
    (w : ∀ z ∈ closedBall 0 R, |F z - H z| ≤ D * depthWeight G α a S i) :
    |Coordinates.shifted R f F x - Coordinates.shifted R g H x| ≤
      (Y * price V ξ d * A + D) * depthWeight G α a S i := by
  have b := in_cube z₀.first.half hx
  have c := in_cube z₀.second.half hx
  have v := depth_variation z₀.exponent p z₀.first.family.geometry z₀.first.family.volume
    (convex_closedBall _ _) u (by norm_num) l z₀.movement b c (a := a) (S := S)
    (fun k => by rw [Pi.add_apply,Pi.add_apply,add_sub_add_right_eq_sub]; exact z₀.change k)
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add v (w _ c))

variable (hx : x ∈ closedBall 0 (R/2/2/2))
include hx pairs

theorem block_change (i : I) :
    |diagBlock R f i x - diagBlock R g i x| ≤
      diagonalMotion V γ c M β B R A C d * depthWeight G (diagonalMotionRate V γ c M β B R α d) a S (i,0) := by
  let b := diagonalChange V γ c (2*M) (β/2) (2*B) (R/2) (averageChange V β B A C d) d
  have y (j : Fin 3) := z₀.charts.diagonal hx (i,j)
  unfold diagBlock
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have p := sum_le_sum (s := univ)
    (f := fun j : Fin 3 => |chartEntry (averaged R f) (i,j) x - chartEntry (averaged R g) (i,j) x|)
    (g := fun _ : Fin 3 =>
      b * depthWeight G (diagonalMotionRate V γ c M β B R α d) a S (i,0))
    (fun j _ => by
      rw [depth_equal (pairs (i,0) (i,j) rfl)]
      exact y j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at p
  exact p.trans_eq (mul_assoc _ _ _).symm

include p l t h in
theorem branch_change (j : J ⊕ I) (r : ℕ) :
    |branch R f U j r x - branch R g W j r x| ≤
      branchMotionCost V γ c M β B R A C ξ Y D d *
        depthWeight G (branchMotionRate V γ c M β B R α d) a S (place ρ j) := by
  have c : 0 ≤ branchMotionCost V γ c M β B R A C ξ Y D d :=
    (abs_nonneg _).trans (le_max_right ..)
  cases j with
  | inl j =>
    have b : x ∈ closedBall 0 (R/2) := closedBall_subset_closedBall
      (by linarith [z₀.radius]) hx
    exact (z₀.lower_change p l b (t j r) (h j r)).trans (mul_le_mul
      (le_max_left ..) (depth_mono (min_le_left ..) a S (ρ j)) depth_pos.le c)
  | inr i =>
    simp only [branch,Sum.elim_inr,place]
    by_cases w : r = 0
    · rw [ite_eq_left w,ite_eq_left w]
      exact (z₀.block_change pairs hx i).trans (mul_le_mul
        ((le_abs_self _).trans (le_max_right ..))
        (depth_mono (min_le_right ..) a S (i,0)) depth_pos.le c)
    rw [ite_eq_right w,ite_eq_right w,sub_zero,abs_zero]
    exact mul_nonneg c depth_pos.le

end PotentialPair

end KSVacuum.Perturbed.Variance.Roots
