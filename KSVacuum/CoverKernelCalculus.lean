import KSVacuum.CoverKernelLifted

/-!
# The same logarithm, square root and inverse square root on all repeated boxes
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
variable {T : Tower I} {d : I → Grid.Sites n m l} {V : ℝ}
    {K L : Lift I → Lift I → ℝ}


variable (w : Lifted d α c C V u f T K)
include w

theorem Lifted.logarithm :
    ∃ L, Represents (grid d) (decay α c C/2) ((C+1)*bill V α c C 3)
      (cfc log (Coordinates.matrix f u))
      (fun r => cfc log (Coordinates.matrix (T r) (fun i => u i.1))) L := by
  obtain ⟨L,b,y⟩ := w.coercive.logs
  have a := y I (quotient _) w.represents.base_compatible
  have t := fun r => y _ (box I (r+1)) (w.represents.compatible r)
  refine ⟨L,b,a.1,?_,fun r => (t r).1,?_⟩
  · rw [w.base] at a
    exact a.2 w.positive
  intro r
  have h := (t r).2
  rw [w.copies] at h
  exact h (w.repeated r)

theorem Lifted.roots :
    let D := inverseMass (bill V α c C 3)
    ∃ R, Represents (grid d) (decay α c C/2) D
      (CFC.sqrt (Coordinates.matrix f u))⁻¹
      (fun r => (CFC.sqrt (Coordinates.matrix (T r) (fun i => u i.1)))⁻¹) R ∧
      Represents (grid d) (decay α c C/2) (C*D) (CFC.sqrt (Coordinates.matrix f u))
        (fun r => CFC.sqrt (Coordinates.matrix (T r) (fun i => u i.1))) (comp K R) := by
  obtain ⟨R,b,y⟩ := w.coercive.inverse_roots
  have a := y I (quotient _) w.represents.base_compatible
  rw [w.base] at a
  have t := fun r => y _ (box I (r+1)) (w.represents.compatible r)
  simp_rw [w.copies] at t
  exact ⟨R,⟨b,a.1,(a.2.2 w.positive).1,fun r => (t r).1,
    fun r => ((t r).2.2 (w.repeated r)).1⟩,w.coercive.reduced.product b,a.2.1,
    (a.2.2 w.positive).2,fun r => (t r).2.1,fun r => ((t r).2.2 (w.repeated r)).2⟩

end Sheets

end KSVacuum.Hessian.Cover
