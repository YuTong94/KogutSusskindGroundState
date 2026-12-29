import KSVacuum.RootedJetMatrix

/-!
# Lifting the maximum-weight tensor estimate to countably many circulation slots
-/

noncomputable section
open Filter Topology Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Series

open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {j r : ℕ} {α C B p : ℝ} {x v : Energy.Lattice}
  {L : Slot → Slot → ℝ} {f : Slots r → ℝ}
variable (a : 0 < α) (h : 0 ≤ C) (hp : 2 ≤ p) (hr : 0 < r)

theorem weighted_nonneg (α : ℝ) (x : Energy.Lattice) (f : Slots r → ℝ) (q : Slots r) :
    0 ≤ weight α x q * |f q| := mul_nonneg (exp_pos _).le (abs_nonneg _)

theorem WithinBudget.finset (b : WithinBudget α x f B) (s : Finset (Slots r)) :
    ∑ q ∈ s, weight α x q * |f q| ≤ B :=
  (b.1.sum_le_tsum _ (fun q _ => weighted_nonneg _ _ _ q)).trans b.2

theorem budget_of_finset
    (b : ∀ s : Finset (Slots r), ∑ q ∈ s, weight α x q * |f q| ≤ B) :
    WithinBudget α x f B :=
  ⟨summable_of_sum_le (weighted_nonneg _ _ _) b,
    Real.tsum_le_of_sum_le (weighted_nonneg _ _ _) b⟩

structure SlotRows (C α p : ℝ) (x v : Energy.Lattice) (L : Slot → Slot → ℝ) : Prop where
  plain : ∀ i (s : Finset Slot), (∑ q ∈ s, |L i q|) ≤
    Local.amplitude C p * (1+(slotDistance x i:ℝ))^2
  rich : ∀ i (s : Finset Slot), (∑ q ∈ s, exp (α * slotDistance v q) * |L i q|) ≤
    exp (α*slotDistance x i/p) * (Local.amplitude C p * (1+(slotDistance x i:ℝ))^2)

theorem SlotRows.restrict (b : SlotRows C α p x v L) (s : Finset Slot) :
    Local.Rows C α p (slotDistance x) (fun q : ↥s => slotDistance v q) (fun i q => L i q) where
  plain i := (sum_attach s (fun q => |L i q|)).trans_le (b.plain i s)
  rich i := (sum_attach s (fun q => exp (α*slotDistance v q) * |L i q|)).trans_le (b.rich i s)

include a h hp hr in
theorem SlotRows.tensor (b : SlotRows C α p x v L) (I : Slots r) :
    WithinBudget α v (Local.kernel L I)
      (Local.rowCost α r * (Local.amplitude C p)^r * weight α x I) := by
  apply budget_of_finset
  intro s
  let t := univ.biUnion (fun i : Fin r => s.image (fun q => q i))
  let emb : ↥s → Local.Legs (↥t) r :=
    fun q i => ⟨q.val i,mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ q.property⟩⟩
  have inj : Function.Injective emb := by
    intro q u e
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))
  have d := (b.restrict t).tensor h a hp hr I
  rw [← sum_attach]
  refine le_trans ?_ d
  exact sum_le_sum_of_injOn emb inj.injOn (subset_univ _)
    (fun _ _ => le_rfl) (fun _ _ _ => mul_nonneg (exp_pos _).le (abs_nonneg _))

end KSVacuum.Haar.Forest.Rect.TreeChart.Series
