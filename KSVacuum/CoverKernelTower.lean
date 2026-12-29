import KSVacuum.CoverKernelLower
import KSVacuum.CoverKernelCopies
import KSVacuum.CoverKernelVolume

/-!
# Cover positivity from finite tiled tori with the same period-independent gap
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Sheets

variable {I : Type} {n m l r : ℕ}


variable [NeZero n] [NeZero m] [NeZero l] [Fintype I] [DecidableEq I]
variable {p : I → Grid.Sites n m l} {A : Lift I → Lift I → ℝ}
variable {α c C : ℝ}

theorem tiled_coercive (code : I → Fin r) (e : Function.Injective (fun i => (p i,code i)))
    (a : 0 < α) (g : 0 < c) (h : Rows (grid p) α C A) (t : ∀ x y, A x y = A y x)
    (j : Invariant A) (b : ∀ k : ℕ, Cube.Matrix.Lower ((box I (k+1)).matrix A) c) :
    Coercive (grid p) α c C (r*8) 3 A := by
  have v : Rows (grid p) α C (fun x y => A y x) := by
    rw [show (fun x y => A y x) = A by funext x y; exact t y x]
    exact h
  exact coercive_repetition (J := fun k => Copies I (k+1)) (fun k => box I (k+1))
    (box_separation p) (fun _ => (j.copies _).compatible) b a g
    (by positivity) (Sheets.growth p code e) h v

end Sheets

end KSVacuum.Hessian.Cover
