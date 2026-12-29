import KSVacuum.CoverKernelRealized

/-!
# Coercivity and trace error for combined physical Hessians
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Sheets
open Coordinates
variable {I : Type} [Fintype I] [DecidableEq I] {n m l k : ℕ}
    {α β C D c : ℝ} {G : Grid (Lift I)} {u : I → ℝ}
    {f : (I → ℝ) → ℝ}

open scoped MatrixOrder
variable [NeZero n] [NeZero m] [NeZero l]
variable {d : I → Grid.Sites n m l} {T : Tower I}
variable (h : Realized (grid d) α C u f T)
    (code : I → Fin k) (e : Function.Injective (fun i => (d i,code i)))
    (a : 0 < α) (g : 0 < c)
    (b : ∀ r, Cube.Matrix.Lower (Coordinates.matrix (T r) (fun x => u x.1)) c)
include h code e a g b

theorem Realized.coercive :
    ∃ K, Coercive (grid d) α c C (k*8) 3 K ∧ Invariant K ∧
      (quotient I).matrix K = Coordinates.matrix f u ∧
      ∀ r, (box I (r+1)).matrix K = Coordinates.matrix (T r) (fun i => u i.1) := by
  obtain ⟨K,m,j,t,z⟩ := h.witness
  have y : ∀ r : ℕ, ((box I (r+1)).matrix K).IsHermitian := by
    intro r
    rw [z]
    exact Coordinates.symmetric (h.tiled r)
  have v := symmetric_limit (J:=fun r => Copies I (r+1)) (fun r => box I (r+1))
    (box_separation d) m a (fun _ => (j.copies _).compatible) y
  refine ⟨K,tiled_coercive code e a g m v j (fun r => ?_),j,t,z⟩
  rw [z]
  exact b r

theorem Realized.logarithm :
    let H := Coordinates.matrix f u
    let B := (C+1)*bill (k*8) α c C 3
    H.PosDef ∧ ∃ L, Rows (grid d) (decay α c C/2) B L ∧
      (quotient I).matrix L = cfc log H ∧
      |log H.det - (quotient I).fundamental L| ≤ Fintype.card I *
        (exp (-(decay α c C/2)*(shortest n m l:ℝ))*B) := by
  obtain ⟨K,w,j,t,_⟩ := h.coercive code e a g b
  have v : ((quotient I).matrix K).IsHermitian := by
    rw [t]
    exact Coordinates.symmetric h.smooth
  have y := w.posDef j.joint.compatible v
  obtain ⟨L,p,s⟩ := w.logarithm_exists
  obtain ⟨o,r⟩ := s I (quotient _) j.joint.compatible y
  dsimp only
  rw [← t]
  exact ⟨y,L,p,o,r _ (separated d)⟩

end Sheets

end KSVacuum.Hessian.Cover
