import KSVacuum.CoverKernelCompress
import KSVacuum.HessianLocalization

/-!
# A normalized tent partition on an auxiliary finite isometric model
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open Cube.Matrix
variable {I J : Type} [Fintype I] [Fintype J] {α C R V : ℝ}
variable {G : Grid I} {F : Grid J} {H : Mat I} {p : I → J}

def pulled (F : Grid J) (R : ℝ) (p : I → J) (z : J) (i : I) :=
  F.windows R z (p i)

/-- The auxiliary centers can lie outside the section on which the vector is supported. -/
theorem pulled_schur (e : F.Doubling R V) (r : 0 < R) (v : 0 ≤ V)
    (s : ∀ i j, F.d (p i) (p j) = G.d i j) (a : 0 < α) (l : G.Bound α C H) :
    Schur (correction (pulled F R p) H) (penalty V R α * C) := by
  apply dominated (H:=Matrix.of fun i j => exp (α*G.d i j)*H i j) l.schur
  · exact mul_nonneg (by positivity) (KSVacuum.Local.cost_pos a 2).le
  intro i j
  have t : 0 ≤ variation (pulled F R p) i j := sum_nonneg fun _ _ => sq_nonneg _
  simp only [correction,Matrix.of_apply,abs_mul,abs_of_pos (exp_pos _),
    abs_of_nonneg (div_nonneg t (by norm_num : (0:ℝ) ≤ 2)),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have q := G.nonneg i j
  have z : G.d i j ^ 2 ≤ KSVacuum.Local.cost α 2 * exp (α*G.d i j) :=
    le_trans (by nlinarith) (KSVacuum.Local.polynomial a 2 q)
  have b := e.smooth r v (p i) (p j)
  rw [s] at b
  refine (div_le_div_of_nonneg_right (b.trans (mul_le_mul_of_nonneg_left z (by positivity)))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold penalty
  ring

theorem pulled_lower (e : F.Doubling R V) (r : 0 < R) (v : 0 ≤ V)
    (s : ∀ i j, F.d (p i) (p j) = G.d i j) (a : 0 < α) (l : G.Bound α C H)
    {c : ℝ} (h : ∀ (S : Finset I), (∀ i j : S, G.d i j ≤ 2*R) →
      Lower (fun i j : S => H i j) c) :
    Lower H (c - penalty V R α * C) := by
  refine local_to_global (w:=pulled F R p) (fun i => F.square r (p i)) ?_ (pulled_schur e r v s a l)
  intro z x
  let S := univ.filter fun i => F.d z (p i) < R
  have t (i j : S) : G.d i j ≤ 2*R := by
    have y := F.tri (p i) z (p j)
    rw [F.flip (p i) z,s] at y
    have m : F.d z (p i) < R := (mem_filter.mp i.property).2
    have n : F.d z (p j) < R := (mem_filter.mp j.property).2
    linarith
  refine compress_lower _ S ?_ (h S t)
  intro i b
  have u : R ≤ F.d z (p i) :=
    le_of_not_gt fun w => b (mem_filter.mpr ⟨mem_univ i,w⟩)
  rw [mask,pulled,F.support R z (p i) u,zero_mul]

end KSVacuum.Hessian.Cover
