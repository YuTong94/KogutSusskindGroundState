import KSVacuum.HessianChartNext

/-!
# Control of a varying derivative by summation in just one label
-/

noncomputable section
open Filter Topology
open scoped ContDiff Classical
namespace KSVacuum.Hessian.Coordinates

open Finset Cube.Matrix
variable {I : Type} [Fintype I] {f : (I → ℝ) → ℝ} {x : I → ℝ}
variable {r : ℕ} (G : Grid I) (j : Fin r → I)
open Real
variable {α β B C V : ℝ} {s : ℕ} {K L : (Fin r → I) → ℝ}

omit [Fintype I] in
theorem cons_diameter (i : I) : diameter G j ≤ diameter G (Fin.cons i j) := by
  apply diameter_le
  intro a b
  simpa only [Fin.cons_succ] using within G (Fin.cons (α := fun _ => I) i j) a.succ b.succ

omit [Fintype I] in
theorem cons_distance (a : Fin r) (i : I) : G.dist (j a) i ≤ diameter G (Fin.cons i j) := by
  simpa only [Fin.cons_succ,Fin.cons_zero] using within G (Fin.cons (α := fun _ => I) i j) a.succ 0

theorem component_bound [NeZero r] (g : G.Growth V s) (hv : 0 ≤ V) (p : 0 < α) (b : 0 ≤ B)
    (h : ContDiffAt ℝ (↑(r+1 : ℕ)) f x)
    (e : ∀ k : Fin (r+1) → I, |entry f x k| ≤ envelope G α B k) :
    ‖fderiv ℝ (component f j) x‖ ≤
      B * exp (-(2*α)*diameter G j) * price V (4*α) s := by
  refine (entry_norm j h).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (g.shell hv (show 0 < 4*α by positivity) (j 0)) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  apply (e _).trans
  rw [envelope,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ b
  rw [exp_le_exp]
  have hd := (Nat.cast_le (α := ℝ)).mpr (cons_diameter G j i)
  have hi := (Nat.cast_le (α := ℝ)).mpr (cons_distance G j 0 i)
  rw [Grid.d]
  linarith [mul_le_mul_of_nonneg_left hd p.le,mul_le_mul_of_nonneg_left hi p.le]

theorem component_variation [NeZero r] {S : Set (I → ℝ)} {y : I → ℝ}
    (g : G.Growth V s) (hv : 0 ≤ V) (p : 0 < α) (b : 0 ≤ B) (c : Convex ℝ S)
    (h : ∀ x ∈ S, ContDiffAt ℝ (↑(r+1 : ℕ)) f x)
    (e : ∀ x ∈ S, ∀ k : Fin (r+1) → I, |entry f x k| ≤ envelope G α B k)
    (hx : x ∈ S) (hy : y ∈ S) :
    |entry f x j - entry f y j| ≤
      B * price V (4*α) s * ‖x-y‖ * exp (-(2*α)*diameter G j) := by
  rw [← Real.norm_eq_abs]
  exact (c.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (component_derivative j (h z hz)).differentiableAt)
    (fun z hz => component_bound G j g hv p b (h z hz) (e z hz)) hy hx).trans_eq (by ring)

end KSVacuum.Hessian.Coordinates
