import KSVacuum.CoverKernelTiledAction
import KSVacuum.CoverKernelPrice
import KSVacuum.CoverKernelTower

/-!
# Direct cover coercivity for the true Hessian of the repeated local action
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

open Filter Topology
variable {X I : Type} {G : Grid X} {A B : X → X → ℝ} {α C D P : ℝ}
variable {J : ℕ → Type} [∀ n, DecidableEq (J n)]

theorem symmetric_limit (q : ∀ n, Period X (J n)) (s : ∀ n, (q n).Separated G n)
    (a : Rows G α C A) (r : 0 < α) (j : ∀ n, (q n).Compatible A)
    (p : ∀ n, ((q n).matrix A).IsHermitian) (x y : X) : A x y = A y x := by
  have t := repetition_limit q s a r j x y
  have u := repetition_limit q s a r j y x
  refine tendsto_nhds_unique t (u.congr fun n => ?_)
  have e := congrArg (fun M : Mat (J n) => M ((q n).project x) ((q n).project y)) (p n).eq
  simpa only [Matrix.conjTranspose_apply,star_trivial] using e

namespace Sheets
open Coordinates
variable {T Ω : Type} [Fintype T] [Fintype Ω] [Fintype I]
variable {F : Ω → (T → ℝ) → ℝ} {p : Ω → T → Lift I} {v : I → ℝ}
variable {n m l k : ℕ} [NeZero n] [NeZero m] [NeZero l] {c : ℝ}

theorem repeated_smooth (h : ∀ u, ContDiffAt ℝ 2 (F u) (sample (p u) v)) (r : ℕ) [NeZero r] :
    ContDiffAt ℝ 2 (repeated r p F) (fun x => v x.1) := by
  unfold repeated action
  exact ContDiffAt.sum fun u _ => ContDiffAt.comp (f:=sample (tiled r p u)) (g:=F u.1)
    _ (h u.1) (sample (tiled r p u)).contDiff.contDiffAt

variable [DecidableEq I] {d : I → Grid.Sites n m l}

theorem local_coercive (code : I → Fin k) (e : Function.Injective (fun i => (d i,code i)))
    (a : 0 < α) (g : 0 < c) (c₀ : 0 ≤ C)
    (h : ∀ u, ContDiffAt ℝ 2 (F u) (sample (p u) v))
    (w : ∀ i, price d α p F v i ≤ C)
    (b : ∀ r : ℕ, Cube.Matrix.Lower
      (Coordinates.matrix (repeated (r+1) p F) (fun x => v x.1)) c) :
    Coercive (grid d) α c C (k*8) 3 (hessian p F v) := by
  have j := hessian_invariant p F v
  have m := hessian_rows a.le c₀ w
  have t : ∀ r : ℕ, ((box I (r+1)).matrix (hessian p F v)).IsHermitian := by
    intro r
    rw [tiled_hessian _ h]
    exact Coordinates.symmetric (repeated_smooth h _)
  have u := symmetric_limit (J:=fun r => Copies I (r+1)) (fun r => box I (r+1))
    (box_separation d) m a (fun _ => (j.copies _).compatible) t
  refine tiled_coercive code e a g m u j (fun r => ?_)
  rw [tiled_hessian _ h]
  exact b r

end Sheets

end KSVacuum.Hessian.Cover
