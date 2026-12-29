import KSVacuum.CoverKernelAliases

/-!
# Recovering the quadratic lower bound on any region shorter than one period
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open Cube.Matrix
variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
variable {J : Type} [Fintype J] {q : Period X I} {f : J → X} {R c : ℝ}


theorem compress_lower {H : Mat J} (w : J → ℝ) (S : Finset J)
    (v : ∀ i, i ∉ S → w i = 0)
    (h : Lower (fun i j : S => H i j) c) :
    c * ∑ i, w i^2 ≤ ∑ i, w i * act H w i := by
  have t (g : J → ℝ) : ∑ i, w i * g i = ∑ i : S, w i * g i := by
    refine (sum_subset (subset_univ S) (f:=fun i => w i*g i) ?_).symm.trans ?_
    · intro i _ hi
      rw [v i hi,zero_mul]
    exact (sum_attach S (fun i => w i*g i)).symm
  have e (i : S) :
      act H w i = act (fun i j : S => H i j) (fun i => w i) i := by
    unfold act
    simpa only [mul_comm] using t (H i)
  simp only [sq]
  rw [t w,t]
  simpa only [e,sq] using h (fun i => w i)

namespace Period
variable [DecidableEq I] [Fintype I]

theorem small_region (a : Rows G α C A) (s : q.Separated G P) (j : q.Compatible A)
    (u : ∀ x y, A x y = A y x) (t : (q.matrix A).IsHermitian) (h : Lower (q.matrix A) c)
    (b : R < P) (e : Function.Injective f) (d : ∀ i k, G.d (f i) (f k) ≤ R) :
    Lower (fun i k => A (f i) (f k)) (c - exp (-α*(P-R))*C) := by
  have l : Function.Injective (q.project ∘ f) := by
    intro i k hi
    apply e
    by_contra y
    exact (not_le.mpr b) ((s (f i) (f k) hi.symm (Ne.symm y)).trans (d i k))
  let M (i k : J) := q.matrix A (q.project (f i)) (q.project (f k))
  let E (i k : J) := A (f i) (f k) - M i k
  have z (i k : J) : E i k = E k i := by
    have p := congrArg (fun H : Mat I => H (q.project (f i)) (q.project (f k))) t.eq
    simp only [Matrix.conjTranspose_apply,star_trivial] at p
    unfold E M
    rw [u,p]
  have v (i : J) : ∑ k, |E i k| ≤ exp (-α*(P-R))*C := by
    simpa only [E,M,abs_sub_comm (A (f i) _)] using image_rows a s j l (f i) (d i)
  have g : Schur E (exp (-α*(P-R))*C) := by
    refine ⟨v,fun k => ?_⟩
    exact le_trans (le_of_eq (sum_congr rfl fun i _ => congrArg abs (z i k))) (v k)
  have p : Lower M c := lower_pull h l
  have m := lower_add p g
  rw [show (fun i k => M i k + E i k) = (fun i k => A (f i) (f k)) from
    funext fun i => funext fun k => add_sub_cancel _ _] at m
  exact m

end Period

end KSVacuum.Hessian.Cover
