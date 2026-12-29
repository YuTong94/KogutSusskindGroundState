import KSVacuum.TensorRows
import KSVacuum.RectTensorSlots

/-!
# Substitution of a countable matrix in all tensor legs
-/

noncomputable section
open Filter Topology Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Series

open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {j r : ℕ} {α C B p : ℝ} {x v : Energy.Lattice}
  {L : Slot → Slot → ℝ} {f : Slots r → ℝ}

def slotAction (L : Slot → Slot → ℝ) (f : Slots r → ℝ) : Slots r → ℝ :=
  fun q => ∑' I, f I * Local.kernel L I q

def slotDistance (x : Energy.Lattice) (a : Slot) := distance x a.1

theorem slot_weight (α : ℝ) (x : Energy.Lattice) (I : Slots r) :
    weight α x I = Local.weight α (slotDistance x) I := rfl

def WithinBudget (α : ℝ) (x : Energy.Lattice) (f : Slots r → ℝ) (B : ℝ) :=
  Summable (fun I => weight α x I * |f I|) ∧ (∑' I, weight α x I * |f I|) ≤ B

theorem within_budget {F : Coefficient r} :
    Controlled F α B ↔ ∀ x, WithinBudget α x (F x) B := Iff.rfl

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
