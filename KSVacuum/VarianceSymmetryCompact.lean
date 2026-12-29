import KSVacuum.VarianceSymmetryLimit

/-!
# A common subsequence for every listed cover coefficient, root and colour
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {I : Type} {u : Filter I} {j d : ℕ} {α C : ℝ}
  {F : I → Coefficient d} {H : Coefficient d} {G : I → Entries} {A : Entries}


theorem controlled_entry (p : 0 < α) (h : Controlled H α C) (v : Energy.Lattice) (q : Slots d) :
    |H v q| ≤ C := by
  have b := controlled_finset h v {q}
  rw [sum_singleton] at b
  have t : 1 ≤ weight α v q := one_le_exp_iff.mpr (mul_nonneg p.le (Nat.cast_nonneg _))
  exact (le_mul_of_one_le_left (abs_nonneg _) t).trans b

abbrev JetAddress := Σ d : ℕ, ℕ × Energy.Lattice × Slots d

/-- Only the coefficients used by the action are carried across the limit. -/
def listedCoordinate (A : Entries) (x : JetAddress) : ℝ :=
  if Local.Listed x.2.1 x.1 ∧ (x.2.1,x.1) ≠ (0,2)
  then A x.2.1 x.1 x.2.2.1 x.2.2.2 else 0

theorem listedCoordinate_bound (p : 0 < α) (h : Series.Admissible A α C) (x : JetAddress) :
    |listedCoordinate A x| ≤ |C| := by
  unfold listedCoordinate
  split
  · rename_i b
    exact (controlled_entry p (h _ _ b.1 b.2) _ _).trans (le_abs_self _)
  simpa only [abs_zero] using abs_nonneg C

structure BoundedEntries (A : Entries) (α C : ℝ) : Prop where
  admissible : Series.Admissible A α C
  classical : ClassicalSymmetry A
  lower : LowerSymmetry A
  slots : SlotSymmetry A

theorem EntryLimit.bounded [u.NeBot] (h : EntryLimit u G A)
    (b : ∀ᶠ i in u, BoundedEntries (G i) α C) : BoundedEntries A α C :=
  ⟨h.admissible (b.mono fun _ a => a.admissible),h.classical (b.mono fun _ a => a.classical),
    h.lower (b.mono fun _ a => a.lower),h.slots (b.mono fun _ a => a.slots)⟩

theorem extract_entries {G : ℕ → Entries} (p : 0 < α)
    (h : ∀ᶠ i in atTop, Series.Admissible (G i) α C) :
    ∃ (A : Entries) (σ : ℕ → ℕ), StrictMono σ ∧ EntryLimit atTop (G ∘ σ) A := by
  let S := {t : JetAddress → ℝ | ∀ x, t x ∈ Metric.closedBall 0 |C|}
  have c : IsCompact S := isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have b : ∀ᶠ i in atTop, listedCoordinate (G i) ∈ S := by
    filter_upwards [h] with i hi
    intro x
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
    exact listedCoordinate_bound p hi x
  obtain ⟨L,_,σ,m,a⟩ := c.tendsto_subseq' (x := fun i => listedCoordinate (G i)) b.frequently
  refine ⟨fun j d v q => L ⟨d,j,v,q⟩,σ,m,?_⟩
  intro j d hj q v t
  simpa only [Function.comp_apply,listedCoordinate,ite_eq_left (And.intro hj q)] using
    tendsto_pi_nhds.mp a ⟨d,j,v,t⟩

theorem extract_bounded {G : ℕ → Entries} (p : 0 < α)
    (h : ∀ᶠ i in atTop, BoundedEntries (G i) α C) :
    ∃ (A : Entries) (σ : ℕ → ℕ), StrictMono σ ∧ EntryLimit atTop (G ∘ σ) A ∧
      BoundedEntries A α C := by
  obtain ⟨A,σ,m,t⟩ := extract_entries p (h.mono fun _ a => a.admissible)
  exact ⟨A,σ,m,t,t.bounded (m.tendsto_atTop.eventually h)⟩

end KSVacuum.Haar.Forest.Rect.Mesh
