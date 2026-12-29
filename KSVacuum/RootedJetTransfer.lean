import KSVacuum.RootedJetBudget
import KSVacuum.TensorDecay

/-!
# Finite child cells and countable slot transfers between two cover levels
-/

noncomputable section
open Filter Topology Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Series

open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {j r : ℕ} {α C B p : ℝ} {x v : Energy.Lattice}
  {L : Slot → Slot → ℝ} {f : Slots r → ℝ}
variable (a : 0 < α) (h : 0 ≤ C) (hr : 0 < r)
  {F G : Coefficient r} {D : ℝ} (b : Controlled F α B)

structure CoverTransfer where
  pitch : ℝ
  parent : Energy.Lattice → Energy.Lattice
  children : Energy.Lattice → Finset Energy.Lattice
  mem : ∀ {x y}, x ∈ children y ↔ parent x = y
  row : Energy.Lattice → Slot → Slot → ℝ

namespace CoverTransfer

variable (T S : CoverTransfer)

def diagonal (j : ℕ) (F : Coefficient r) : Coefficient r :=
  fun v q => T.pitch / T.pitch^j * ∑ x ∈ T.children v, slotAction (T.row x) (F x) q

structure Control (C α : ℝ) : Prop where
  large : 2 ≤ T.pitch
  count : ∀ v, ((T.children v).card:ℝ) ≤ C * T.pitch^3
  rows : ∀ x, SlotRows C α T.pitch x (T.parent x) (T.row x)

variable {T S} (u : T.Control C α) (w : S.Control C α)

include a h hr u b in
theorem Control.cell {x v : Energy.Lattice} (e : x ∈ T.children v) :
    WithinBudget α v (slotAction (T.row x) (F x))
      (Local.rowCost α r * Local.amplitude C T.pitch ^ r * B) := by
  rw [← T.mem.mp e]
  exact (u.rows x).action a h u.large hr (b x)

include a h hr u b in
theorem Control.decay (j : ℕ) (pB : 0 ≤ B) :
    Controlled (T.diagonal j F) α (Local.decayCost C α r * Local.factor j r T.pitch * B) := by
  have hp : 0 < T.pitch := lt_of_lt_of_le (by norm_num) u.large
  have e := Local.rowCost_nonneg a r
  have t := Local.amp_nonneg h u.large
  rw [← Local.balance _ _ _ hp]
  rw [within_budget]
  intro v
  have z := WithinBudget.sum (T.children v) (F := fun x => slotAction (T.row x) (F x))
    (c := fun _ => Local.rowCost α r * Local.amplitude C T.pitch ^ r * B)
    (fun _ hx => u.cell a h hr b hx)
  rw [sum_const,nsmul_eq_mul] at z
  exact (z.mono (mul_le_mul_of_nonneg_right (u.count v)
    (by positivity))).scale (by positivity : 0 ≤ T.pitch / T.pitch^j)

include a h u b in
theorem Control.rate (pB : 0 ≤ B) (l : Local.Listed j r) (e : (j,r) ≠ (0,2))
    {n : ℕ} (v : 2^n ≤ T.pitch) :
    Controlled (T.diagonal j F) α
      (Local.decayCost C α r * Local.cost (1/2) r * (3/4)^n * B) := by
  rw [within_budget]
  intro x
  apply ((within_budget.mp (u.decay a h (by have := l.1; omega) b j pB)) x).mono
  rw [mul_assoc (Local.decayCost C α r) (Local.cost _ _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Local.geometric l e v)
    (Local.decayCost_nonneg h a r)) pB

end CoverTransfer

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
