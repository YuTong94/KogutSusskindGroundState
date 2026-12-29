import KSVacuum.RootedJetTransfer
import KSVacuum.RootedJetCompose

/-!
# Composing cover transfers with finite fibres and countable intermediate slots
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

namespace CoverTransfer

variable {T S : CoverTransfer} (u : T.Control C α) (w : S.Control C α)

def combine (T S : CoverTransfer) : CoverTransfer where
  pitch := T.pitch*S.pitch
  parent := S.parent ∘ T.parent
  children v := (S.children v).biUnion T.children
  mem := by
    intro x y
    simp only [mem_biUnion,T.mem,S.mem,Function.comp_apply]
    exact ⟨fun ⟨v,e,h⟩ => h.symm ▸ e,fun h => ⟨_,h,rfl⟩⟩
  row x := rowCompose (T.row x) (S.row (T.parent x))

theorem children_disjoint (T : CoverTransfer) (s : Finset Energy.Lattice) :
    Set.PairwiseDisjoint (↑s) T.children := by
  intro x hx y hy e
  refine disjoint_left.mpr ?_
  intro i h k
  exact e ((T.mem.mp h).symm.trans (T.mem.mp k))

theorem push_scale (L : Slot → Slot → ℝ) (D : ℝ) (f : Slots r → ℝ) (q : Slots r) :
    slotAction L (fun i => D * f i) q = D * slotAction L f q := by
  simp only [slotAction,mul_assoc,tsum_mul_left]

include a h hr u in
theorem Control.push_sum {I : Type} {f : I → Slots r → ℝ} {c : I → ℝ}
    (s : Finset I) (b : ∀ i ∈ s, WithinBudget α x (f i) (c i)) (q : Slots r) :
    slotAction (T.row x) (fun J => ∑ i ∈ s, f i J) q =
      ∑ i ∈ s, slotAction (T.row x) (f i) q := by
  simp only [slotAction,sum_mul]
  exact Summable.tsum_finsetSum fun i hi => (u.rows x).summable a h u.large hr (b i hi) q

include a h hr u w b

theorem Control.intermediate (j : ℕ) (y : Energy.Lattice) (q : Slots r) :
    slotAction (S.row y) (T.diagonal j F y) q =
      T.pitch / T.pitch^j * ∑ x ∈ T.children y, slotAction ((T.combine S).row x) (F x) q := by
  unfold diagonal
  rw [push_scale,w.push_sum a h hr (f := fun x => slotAction (T.row x) (F x))
    (c := fun _ => Local.rowCost α r * Local.amplitude C T.pitch ^ r * B)
    (T.children y) (fun _ e => u.cell a h hr b e)]
  congr 1
  refine sum_congr rfl fun x e => ?_
  rw [← T.mem.mp e]
  exact congrFun ((u.rows x).compose a h u.large hr (w.rows _) w.large (b x)) q

theorem Control.composition (j : ℕ) :
    S.diagonal j (T.diagonal j F) = (T.combine S).diagonal j F := by
  funext v q
  rw [diagonal,diagonal]
  simp only [u.intermediate a h hr b w,← mul_sum]
  simp only [combine,sum_biUnion (T.children_disjoint (S.children v)),mul_pow]
  ring

end CoverTransfer

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
