import KSVacuum.CoverKernelSpanPush

/-!
# Extending a chain of least lifts on a common rectangle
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
  [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] [NeZero k]
  {X Y L o d r p s : ℕ} [NeZero X] [NeZero Y] [NeZero L] [NeZero o]
  {u v : AxisMap r} {u' v' : AxisMap s} {c B β : ℝ}
variable {child : PeriodicGrid.Family u v N M X Y c B β}
  {parent : PeriodicGrid.Family u' v' n m X Y c B β}
  {Q : Mesh k N M (l*k) n m l}
  {D : Responses u v c}
  {F : (Edge n m l → Color) → Edge N M (l*k) → ℍ}
  {room : Context X Y L c B β}
variable {N₀ M₀ T₀ : ℕ}
  {C : Vert N₀ M₀ T₀ → Vert N M (l*k)}
  {H : (Edge N M (l*k) → Color) → Edge N₀ M₀ T₀ → ℍ}

/-- Append a coarser least lift. The observation uses the product pitch, while
the microscopic torus, the original stencil, and all row constants are unchanged. -/
theorem Chain.snoc (w : Chain room o d child p C H) (h : Step child parent Q D F) :
    Chain room o d parent (p*k) (Q.parentCell ∘ C) (fun R => H (colourField (F R))) := by
  refine ⟨w.large.trans (Nat.le_mul_of_pos_right _ (NeZero.pos k)),
    Compression.step Q w.compress,fun R => w.skew (colourField (F R)),?_⟩
  intro R x a
  obtain ⟨J,z,g⟩ := w.signals (colourField (F R)) x a
  exact ⟨J,z,g.push h⟩

end KSVacuum.Haar.Forest.Rect.Linearized.Span
