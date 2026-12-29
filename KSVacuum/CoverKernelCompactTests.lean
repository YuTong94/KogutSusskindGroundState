import KSVacuum.VarianceSymmetryHistoryDescend

/-!
# Observing one field after the earlier descending levels have passed
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

open ProbabilityTheory Set
open scoped ProbabilityTheory

namespace GridRun
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β : ℝ}
  {i j : ℕ} {scale : ℕ → ℝ} {ρ : ℝ}
variable (t : GridRun X Y c B β n) (scale : ℕ → ℝ) (ρ : ℝ)

/-- Levels are numbered from fine to coarse. Descending to level i from j
retains precisely the tests with indices in the closed interval [i,j]. -/
def interval (i j : ℕ) : Set t.Path :=
  {q | ∀ k, i ≤ k → k ≤ j → q k ∈ (t.level k).good ρ (scale k)}

theorem interval_measurable (i j : ℕ) : MeasurableSet (t.interval scale ρ i j) := by
  unfold interval
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurable_pi_apply k (GridLevel.good_closed ..).measurableSet

theorem interval_zero (j : ℕ) : t.interval scale ρ 0 j = t.pathTests scale ρ j := by
  ext q
  exact ⟨fun h k e => h k (Nat.zero_le _) e, fun h k _ => h k⟩

theorem interval_one (i : ℕ) (q : t.Path) :
    q ∈ t.interval scale ρ i i ↔ q i ∈ (t.level i).good ρ (scale i) := by
  refine ⟨fun h => h i le_rfl le_rfl,fun h k p b => ?_⟩
  obtain rfl := p.antisymm b
  exact h

theorem interval_write (v : i ≤ j) (q : t.Path) (y : (t.level (j+1)).Links) :
    t.write (j+1) (y,q) ∈ t.interval scale ρ i (j+1) ↔
      q ∈ t.interval scale ρ i j ∧ y ∈ (t.level (j+1)).good ρ (scale (j+1)) := by
  constructor
  · intro d
    constructor
    · intro k p b
      have a := d k p (Nat.le_succ_of_le b)
      rw [write,Function.update_of_ne (Nat.lt_succ_of_le b).ne] at a
      exact a
    have a := d (j+1) (Nat.le_succ_of_le v) le_rfl
    rw [write,Function.update_self] at a
    exact a
  intro d k p b
  obtain u|u := b.eq_or_lt
  · subst k
    rw [write,Function.update_self]
    exact d.2
  rw [write,Function.update_of_ne u.ne]
  exact d.1 k p (Nat.le_of_lt_succ u)

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
