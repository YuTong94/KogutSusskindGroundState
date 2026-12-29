import KSVacuum.HessianChartFrame
import KSVacuum.WindowFamily

/-!
# Principal restrictions of comparison errors on translated windows
-/

noncomputable section
open Filter Topology
open scoped ContDiff Classical
namespace KSVacuum.Hessian.Coordinates

open Finset Cube.Matrix Real
variable {I : Type} [Fintype I] {G : Grid I}
  {H K : Mat I} {A B C L V R E : ℝ} {s : ℕ} (S : Finset I)

def mask (S : Finset I) (H : Mat I) : Mat I :=
  Matrix.of fun i j => if i ∈ S ∧ j ∈ S then H i j else 0

theorem masked_row (c : 0 ≤ B) (t : ∀ i ∈ S, ∀ j ∈ S, |H i j| ≤ B) (i : I) :
    ∑ j, |mask S H i j| ≤ S.card * B := by
  have a : ∑ j, |mask S H i j| = ∑ j ∈ S, |mask S H i j| := by
    symm
    apply sum_subset (subset_univ _)
    intro j _ h
    simp [mask,h]
  rw [a,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro j hj
  by_cases hi : i ∈ S
  · simpa [mask,hi,hj] using t i hi j hj
  simp [mask,hi,c]

theorem masked (c : 0 ≤ B) (t : ∀ i ∈ S, ∀ j ∈ S, |H i j| ≤ B) :
    Schur (mask S H) (S.card * B) := by
  refine ⟨masked_row S c t,fun j => ?_⟩
  have h := masked_row S (H := H.transpose) c (fun i hi k hk => t k hk i hi) j
  simpa only [mask,Matrix.of_apply,Matrix.transpose_apply,and_comm] using h

theorem masked_form (x : I → ℝ) (hx : ∀ i, i ∉ S → x i = 0) :
    ∑ i, x i * act (mask S H) x i = ∑ i, x i * act H x i := by
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ S
  · apply congrArg (x i * ·)
    refine sum_congr rfl fun j _ => ?_
    by_cases a : j ∈ S
    · simp [mask,h,a]
    rw [hx _ a,mul_zero,mul_zero]
  rw [hx _ h,zero_mul,zero_mul]

theorem schur_add (a : Schur H B) (b : Schur K C) : Schur (H+K) (B+C) := by
  constructor
  · intro i
    refine le_trans ?_ (add_le_add (a.row i) (b.row i))
    rw [← sum_add_distrib]
    exact sum_le_sum fun _ _ => abs_add_le _ _
  intro j
  refine le_trans ?_ (add_le_add (a.col j) (b.col j))
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_add_le _ _

end KSVacuum.Hessian.Coordinates
