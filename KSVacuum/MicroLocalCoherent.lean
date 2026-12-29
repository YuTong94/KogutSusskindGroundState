import KSVacuum.MicroLocalParallelInitial
import KSVacuum.MicroLocalParallelNext
import KSVacuum.MicroLocalParallelRow
import KSVacuum.MicroLocalParallelFirst
import KSVacuum.MicroLocalInduction

/-!
# One bound for all orders up to a fixed degree on every spatial covering
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open scoped Quaternion RealInnerProductSpace
open Physical Physical.PW.Micro Physical.MicroEuler
open Atlas
variable {N M T : ℕ} [NeZero N] [NeZero M]
  {r S δ c : ℝ} {U V : Edge N M T → GroupQ}
variable {n m l : ℕ} [NeZero n] [NeZero m] {h : ParentTiling n m l N M T}
open Locality Finset
variable {x : Input n m} {a : SpatialSite N M} {j : ℕ} {k z p q C D : ℝ}
  {f g : Source n m} {F G : Source N M}
variable {i : ℕ}

structure Coherent (r k p C : ℝ) (i : ℕ) : Prop where
  one : Decomposition r k p C i
  two : ∀ {n m l N M T : ℕ} [NeZero n] [NeZero m] [NeZero N] [NeZero M]
    (h : ParentTiling n m l N M T) {j : ℕ}, FitsWindow n m l (4*j) → Matching h j r k p C i

def AllOrders (r k p : ℝ) (d : ℕ) := ∃ C, ∀ i ≤ d, Coherent r k p C i

theorem Coherent.grow (d : Coherent r k p C i) (v : Level p) (t : C ≤ D) :
    Coherent r k p D i :=
  ⟨d.one.grow v t,by
    intro n m l N M T _ _ _ _ h j w e
    exact (d.two h w e).enlarge t v.pos.le⟩

theorem cohere (b : Decomposition r k p C i) (v : Level p) (D : ℝ)
    (t : ∀ {n m l N M T : ℕ} [NeZero n] [NeZero m] [NeZero N] [NeZero M]
      (h : ParentTiling n m l N M T) {j : ℕ}, FitsWindow n m l (4*j) → Matching h j r k p D i) :
    Coherent r k p (max C D) i := by
  refine ⟨b.grow v (le_max_left ..),?_⟩
  intro n m l N M T _ _ _ _ h j w e
  exact (t h w e).enlarge (le_max_right ..) v.pos.le

theorem AllOrders.more (b : AllOrders r k p i) (v : Level p)
    (d : Coherent r k p D (i+1)) : AllOrders r k p (i+1) := by
  obtain ⟨C,t⟩ := b
  refine ⟨max C D,?_⟩
  intro u hu
  rcases eq_or_lt_of_le hu with e|e
  · subst u
    exact d.grow v (le_max_right ..)
  exact (t u (Nat.le_of_lt_succ e)).grow v (le_max_left ..)

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
