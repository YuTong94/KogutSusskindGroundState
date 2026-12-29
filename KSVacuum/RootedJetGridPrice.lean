import KSVacuum.RootedJetGridFixed
import KSVacuum.RootedJetGridWindows

/-!
# Common rank prices for the cover updates at every allowed pitch
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {X Y : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ : ℝ}
variable {n i j l : ℕ} (t : GridRun X Y c B β n)
open Finset
open Linearized
variable {W : Finset (Σ k : ℕ, Window k)} {ρ τ H : ℝ}
  {U V : GridLevel X Y c B β} (h : GridMove U V)
variable {D : ℝ} {G : Entries} (p : 0 < α)
  (uses : t.Uses W) (slow : ∀ i, ∀ e : i < n, (t.move i e).Slow α)
  (sz : t.Fits α A n) (adm : Series.Admissible G α D)
attribute [local irreducible] flatTensorPrice flatExponent

def windowPrice (W : Finset (Σ k : ℕ, Window k)) (α B β D : ℝ) (r : ℕ) (H : ℝ) :=
  max D (∑ x ∈ W, |flatTensorPrice x.2 α H (rateOf β) (matrixPrice B β) B (r/11) (r%11)|)

theorem tensor_le_price {j r : ℕ} (a : h.windowData ∈ W) (e : r ∈ rowDegrees j) :
    flatTensorPrice h.w α H (rateOf β) (matrixPrice B β) B j r ≤
      windowPrice W α B β D (Local.rank j r) H := by
  have z := (row_mem.mp e).1.orders.2
  have q : Local.rank j r / 11 = j := by unfold Local.rank; omega
  have m : Local.rank j r % 11 = r := by unfold Local.rank; omega
  rw [windowPrice,q,m]
  apply le_max_of_le_right
  exact (le_abs_self _).trans (single_le_sum (f := fun x : Σ k : ℕ, Window k =>
    |flatTensorPrice x.2 α H (rateOf β) (matrixPrice B β) B j r|) (fun _ _ => abs_nonneg _) a)

include p uses slow sz adm in
theorem GridRun.prices : t.Prices G α A (windowPrice W α B β D) := by
  constructor
  · intro j r e H _
    obtain ⟨u,v⟩ := row_mem.mp e
    exact (adm j r u v).increase (le_max_left _ _)
  intro i a F u b H _ f j r e
  have v := (t.move i a).fixed_output p (sz i a a) u b e (slow i a) f
  exact v.increase (tensor_le_price (t.move i a) (uses i a) e)

end KSVacuum.Haar.Forest.Rect.Mesh
