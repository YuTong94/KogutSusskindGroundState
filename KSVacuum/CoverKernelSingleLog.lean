import KSVacuum.CoverKernelRealized
import KSVacuum.CoverKernelWidth

/-!
# A single physical input and a period bound suffice for the logarithmic trace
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
variable {T : Tower I}

theorem Realized.nonneg (h : Realized G α C u f T) : 0 ≤ C := by
  obtain ⟨_,b,_⟩ := h.witness
  exact b.pos

theorem Realized.raise (h : Realized G α C u f T) (e : C ≤ D) : Realized G α D u f T := by
  obtain ⟨K,b,r⟩ := h.witness
  exact ⟨h.smooth,h.tiled,K,⟨b.rate,b.pos.trans e,fun x => (b.total x).cost e⟩,r⟩

variable [NeZero n] [NeZero m] [NeZero l]
variable {d : I → Grid.Sites n m l}
variable (h : Realized (grid d) α C u f T)
    (code : I → Fin k) (e : Function.Injective (fun i => (d i,code i)))
    (a : 0 < α) (g : 0 < c) (b : Cube.Matrix.Lower (Coordinates.matrix f u) c)
    (size : periodFloor α C c ≤ (shortest n m l:ℝ))
include h code e a g b size

theorem Realized.single :
    ∃ K, Coercive (grid d) α (c/2) C (k*8) 3 K ∧ Invariant K ∧
      (quotient I).matrix K = Coordinates.matrix f u ∧
      ∀ r, (box I (r+1)).matrix K = Coordinates.matrix (T r) (fun i => u i.1) := by
  obtain ⟨K,m,j,t,z⟩ := h.witness
  have y : ∀ r : ℕ, ((box I (r+1)).matrix K).IsHermitian := by
    intro r
    rw [z]
    exact Coordinates.symmetric (h.tiled r)
  have v := symmetric_limit (J:=fun r => Copies I (r+1)) (fun r => box I (r+1))
    (box_separation d) m a (fun _ => (j.copies _).compatible) y
  have l : Cube.Matrix.Lower ((quotient I).matrix K) c := t.symm ▸ b
  exact ⟨K,single_coercive m a j v l (wide_of_floor a m.pos g size) code e g,j,t,z⟩

theorem Realized.single_log :
    let H := Coordinates.matrix f u
    let B := (C+1)*bill (k*8) α (c/2) C 3
    H.PosDef ∧ ∃ L, Rows (grid d) (decay α (c/2) C/2) B L ∧
      (quotient I).matrix L = cfc log H ∧
      |log H.det - (quotient I).fundamental L| ≤ Fintype.card I *
        (exp (-(decay α (c/2) C/2)*(shortest n m l:ℝ))*B) := by
  obtain ⟨K,w,j,t,_⟩ := h.single code e a g b size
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
