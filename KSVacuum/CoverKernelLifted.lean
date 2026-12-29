import KSVacuum.CoverKernelSingleLog
import KSVacuum.CoverKernelOperational

/-!
# A coercive lift and simultaneous repetition of all matrix entries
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


structure Lifted (d : I → Grid.Sites n m l) (α c C V : ℝ) (u : I → ℝ)
    (f : (I → ℝ) → ℝ) (T : Tower I) (K : Lift I → Lift I → ℝ) : Prop where
  coercive : Coercive (grid d) α c C V 3 K
  invariant : Invariant K
  base : (quotient I).matrix K = Coordinates.matrix f u
  copies : ∀ r, (box I (r+1)).matrix K = Coordinates.matrix (T r) (fun i => u i.1)
  positive : (Coordinates.matrix f u).PosDef
  repeated : ∀ r, (Coordinates.matrix (T r) (fun i => u i.1)).PosDef

/-- Equalities to a single kernel, including summable rows and compatibility needed for products. -/
structure Represents (G : Grid (Lift I)) (α C : ℝ) (A : Matrix I I ℝ)
    (B : ∀ r : ℕ, Matrix (Copies I (r+1)) (Copies I (r+1)) ℝ)
    (K : Lift I → Lift I → ℝ) : Prop where
  rows : Rows G α C K
  base_compatible : (quotient I).Compatible K
  base : (quotient I).matrix K = A
  compatible : ∀ r : ℕ, (box I (r+1)).Compatible K
  copies : ∀ r, (box I (r+1)).matrix K = B r

omit [Fintype I] in
theorem Lifted.represents (w : Lifted d α c C V u f T K) :
    Represents (grid d) (decay α c C/2) C (Coordinates.matrix f u)
      (fun r => Coordinates.matrix (T r) (fun i => u i.1)) K :=
  ⟨w.coercive.reduced,w.invariant.joint.compatible,w.base,
    fun _ => (w.invariant.copies _).compatible,w.copies⟩

variable [NeZero n] [NeZero m] [NeZero l]

theorem Realized.lifted (h : Realized (grid d) α C u f T)
    (code : I → Fin k) (e : Function.Injective (fun i => (d i,code i)))
    (a : 0 < α) (g : 0 < c) (b : Cube.Matrix.Lower (Coordinates.matrix f u) c)
    (size : periodFloor α C c ≤ (shortest n m l:ℝ)) :
    ∃ K, Lifted d α (c/2) C (k*8) u f T K := by
  obtain ⟨K,w,j,t,z⟩ := h.single code e a g b size
  refine ⟨K,w,j,t,z,?_,?_⟩
  · rw [← t]
    apply w.posDef j.joint.compatible
    rw [t]
    exact Coordinates.symmetric h.smooth
  intro r
  rw [← z]
  apply w.posDef (j.copies _).compatible
  rw [z]
  exact Coordinates.symmetric (h.tiled r)

end Sheets

end KSVacuum.Hessian.Cover
