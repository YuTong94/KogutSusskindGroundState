import KSVacuum.VarianceSymmetryHistoryRun

/-!
# Retaining the entire realized sequence of links in a single Borel space
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ z S W E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

namespace GridRun
variable (t : GridRun X Y c B β n) {i : ℕ} (scale : ℕ → ℝ) (ρ : ℝ)

open Set

/-- Positions beyond the retained terminal index have the identity field. -/
abbrev Path := ∀ j, (t.level j).Links

def write (i : ℕ) (u : (t.level i).Links × t.Path) : t.Path :=
  Function.update u.2 i u.1

theorem write_measurable (i : ℕ) : Measurable (t.write i) :=
  measurable_update'.comp measurable_swap

def extendPath (i : ℕ) (hi : i < n) (p : t.Path) : t.Path :=
  t.write (i+1) ((t.move i hi).P.block (p i),p)

theorem extendPath_measurable (hi : i < n) : Measurable (t.extendPath i hi) :=
  (t.write_measurable _).comp (((t.move i hi).P.block_measurable.comp
    (measurable_pi_apply i)).prodMk measurable_id)

def record : ∀ i, i ≤ n → (t.level 0).Links → t.Path
  | 0, _ => Function.update (1 : t.Path) 0
  | i+1, hi => t.extendPath i hi ∘ record i (Nat.le_of_succ_le hi)

theorem record_measurable (hi : i ≤ n) : Measurable (t.record i hi) := by
  induction i with
  | zero => exact measurable_update (1 : t.Path) (a := 0)
  | succ i a => exact (t.extendPath_measurable hi).comp (a (Nat.le_of_succ_le hi))

theorem record_apply (hi : i ≤ n) (x : (t.level 0).Links) {j : ℕ} (hj : j ≤ i) :
    t.record i hi x j = t.historyField j (hj.trans hi) x := by
  induction i generalizing j with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact Function.update_self 0 x (1 : t.Path)
  | succ i a =>
    obtain e|e := hj.eq_or_lt
    · subst j
      rw [record,Function.comp_apply,extendPath,write,Function.update_self,
        a (Nat.le_of_succ_le hi) le_rfl]
      rfl
    rw [record,Function.comp_apply,extendPath,write,Function.update_of_ne e.ne]
    exact a _ (Nat.le_of_lt_succ e)

def pathTests (i : ℕ) : Set t.Path :=
  {p | ∀ j, j ≤ i → p j ∈ (t.level j).good ρ (scale j)}

theorem pathTests_measurable (i : ℕ) : MeasurableSet (t.pathTests scale ρ i) := by
  unfold pathTests
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurable_pi_apply j (GridLevel.good_closed ..).measurableSet

theorem record_tests (hi : i ≤ n) :
    t.record i hi ⁻¹' t.pathTests scale ρ i = t.passes scale ρ i hi := by
  ext x
  constructor
  · intro a j hj
    rw [← record_apply t hi x hj]
    exact a j hj
  intro a j hj
  rw [record_apply t hi x hj]
  exact a j hj

theorem write_tests (p : t.Path) (y : (t.level (i+1)).Links) :
    t.write (i+1) (y,p) ∈ t.pathTests scale ρ (i+1) ↔
      p ∈ t.pathTests scale ρ i ∧ y ∈ (t.level (i+1)).good ρ (scale (i+1)) := by
  constructor
  · intro d
    constructor
    · intro j hj
      have a := d j (Nat.le_succ_of_le hj)
      rw [write,Function.update_of_ne (Nat.lt_succ_of_le hj).ne] at a
      exact a
    have a := d (i+1) le_rfl
    rw [write,Function.update_self] at a
    exact a
  intro d j hj
  obtain e|e := hj.eq_or_lt
  · subst j
    rw [write,Function.update_self]
    exact d.2
  rw [write,Function.update_of_ne e.ne]
  exact d.1 j (Nat.le_of_lt_succ e)

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
