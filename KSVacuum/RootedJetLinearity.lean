import KSVacuum.RootedJetCombine

/-!
# Linearity on the space of controlled coefficients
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

theorem Controlled.increase (b : Controlled F α B) (u : B ≤ D) : Controlled F α D :=
  within_budget.mpr fun x => (within_budget.mp b x).mono u

theorem Controlled.sum {I : Type} (s : Finset I) {F : I → Coefficient r} {c : I → ℝ}
    (b : ∀ i ∈ s, Controlled (F i) α (c i)) :
    Controlled (∑ i ∈ s, F i) α (∑ i ∈ s, c i) := by
  apply within_budget.mpr
  intro x
  have t := WithinBudget.sum s (F := fun i => F i x) (c := c)
    (fun i hi => within_budget.mp (b i hi) x)
  have e : (∑ i ∈ s, F i) x = (fun q => ∑ i ∈ s, F i x q) := by
    funext q
    simp only [Finset.sum_apply]
  rw [e]
  exact t

namespace CoverTransfer
variable {T : CoverTransfer} (u : T.Control C α)

include a h hr u in
theorem Control.diagonal_sum {I : Type} (j : ℕ) (s : Finset I)
    {F : I → Coefficient r} {c : I → ℝ}
    (b : ∀ i ∈ s, Controlled (F i) α (c i)) :
    T.diagonal j (∑ i ∈ s, F i) = ∑ i ∈ s, T.diagonal j (F i) := by
  funext v q
  simp only [Finset.sum_apply,diagonal,← mul_sum]
  rw [sum_comm (s := s)]
  congr 1
  apply sum_congr rfl
  intro x _
  have e : (∑ i ∈ s, F i x) = (fun q => ∑ i ∈ s, F i x q) := by
    funext p
    rw [Finset.sum_apply]
  rw [e]
  exact u.push_sum a h hr (x := x) (f := fun i => F i x) (c := c) s
    (fun i hi => within_budget.mp (b i hi) x) q

end CoverTransfer

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
