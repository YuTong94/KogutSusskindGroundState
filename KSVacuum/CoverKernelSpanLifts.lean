import KSVacuum.CoverKernelSpanTransition

/-!
# Uniform total-pitch control for a finite sequence of physical lifts
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Linearized.Span

open scoped Quaternion
open Atlas TreeChart Multiplicative Mesh
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid PeriodicGrid.Forms Fin.CommRing
open Exhaustion.Energy Exhaustion.Energy.Flow

variable {k n m l N M T : ℕ}
  [NeZero n] [NeZero m] [NeZero l]
  {X Y L o d r p s : ℕ} [NeZero X] [NeZero Y] [NeZero L] [NeZero o]
  {u v : AxisMap r} {u' v' : AxisMap s} {c B β : ℝ}

/-- A nonempty finite sequence of physical least lifts. Each constructor
requires only the single mesh data, spatial compatibility and minimality.
The index counts the transitions and the two maps compose in opposite orders. -/
inductive Lifts (X Y k : ℕ) [NeZero X] [NeZero Y] (c B β : ℝ) :
    {N M T n m l s : ℕ} → [NeZero n] → [NeZero m] → [NeZero l] →
    {u' v' : AxisMap s} → PeriodicGrid.Family u' v' n m X Y c B β →
    ℕ → (Vert N M T → Vert n m l) →
    ((Edge n m l → Color) → Edge N M T → ℍ) → Prop
  | single {N M T n m l r s : ℕ}
      [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
      {u v : AxisMap r} {u' v' : AxisMap s}
      {parent : PeriodicGrid.Family u' v' n m X Y c B β}
      {P : Mesh k N M T n m l} {D : Responses u v c}
      {F : (Edge n m l → Color) → Edge N M T → ℍ}
      (h : Transition parent P D F) :
      Lifts X Y k c B β parent 1 P.parentCell F
  | snoc {N₀ M₀ T₀ N M T n m l r s i : ℕ}
      [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
      {u v : AxisMap r} {u' v' : AxisMap s}
      {parent : PeriodicGrid.Family u' v' n m X Y c B β}
      {P : Mesh k N M T n m l} {D : Responses u v c}
      {F : (Edge n m l → Color) → Edge N M T → ℍ}
      {C : Vert N₀ M₀ T₀ → Vert N M T}
      {H : (Edge N M T → Color) → Edge N₀ M₀ T₀ → ℍ}
      (h : Transition parent P D F)
      (w : Lifts X Y k c B β h.input.grids.child i C H) :
      Lifts X Y k c B β parent (i+1) (P.parentCell ∘ C) (fun R => H (colourField (F R)))

variable {parent : PeriodicGrid.Family u' v' n m X Y c B β}
  {i : ℕ} {C : Vert N M T → Vert n m l}
  {F : (Edge n m l → Color) → Edge N M T → ℍ}

theorem Lifts.realized (h : Lifts X Y k c B β parent i C F) :
    Realized parent (k^i) C F := by
  induction h with
  | single a => rw [pow_one]; exact a.first
  | snoc a _ ih => rw [pow_succ]; exact a.snoc ih

/-- Uniform multiscale weighted curl bound, including an unequal first mesh.
The constant sees the aspect and rate but no count of levels. -/
theorem Lifts.bound (h : Lifts X Y k c B β parent i C F) :
    CurlBound (k^i) β (cost29 B β) C F := by
  obtain ⟨_,_,_,_,_,_,a⟩ := h.realized
  exact a.bound

end KSVacuum.Haar.Forest.Rect.Linearized.Span
