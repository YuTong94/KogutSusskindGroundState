import KSVacuum.RegularUpperTailHypotheses

/-!
# The equal-grid failure recurrence with earlier exceptional blocks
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
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ S E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

open TreeChart.RegularAction Folding
variable {i j r : ℕ} {L H R θ : ℝ}
variable {W : Finset (Σ k : ℕ, Window k)} {z : ℕ → ℝ}

variable {δ κ P V₀ : ℝ} {D₀ : ℕ → ℝ}

namespace GridRun
variable (t : GridRun X Y c B β n)
  {ν : Measure (t.level 0).Links} [IsFiniteMeasure ν]
  {D : Set (t.level 0).Links}

variable {J : ℕ → ℕ} {F₀ : ℕ → Set (t.level 0).Links}

variable (s : t.Spacings z) (p : 0 < z 0) (hρ : 0 < ρ)
  (w : t.ShortFailure ν z ρ δ r)
  (m : t.ReflectedFailures ν z ρ r J D₀ F₀)
include s p hρ w m

/-- Every earlier exceptional block loses precisely eight powers of
the current rooted probability. -/
theorem recurrence (b : i ≤ n) :
    D₀ i ^ J i ≤ exp (-δ * J i * z i ^ (-Scales.q)) +
      if i ≤ r then 0 else
        ∑ j ∈ Finset.range (i-r+1),
          9 * (t.level j).sites * (D₀ i ^ (J i - 8) * D₀ j) := by
  have u := w i b (F₀ i) (m.many i b)
  rw [← m.count i b] at u
  split
  · rename_i a
    rw [earlier,ite_eq_left a,Set.inter_univ,m.full i b] at u
    rwa [add_zero]
  rename_i q
  have v := t.rejected s p hρ ((Nat.sub_le i r).trans b) (D := F₀ i) (ν := ν)
    (D₀ := fun j => D₀ i ^ (J i - 8) * D₀ j)
    (fun j hj f => m.exception i b (lt_of_not_ge q) j _ hj f)
  rw [earlier,ite_eq_right q] at u
  refine le_trans ?_ (add_le_add u v)
  have e := measureReal_union_le (μ := ν)
    (F₀ i ∩ t.passes z ρ (i-r) ((Nat.sub_le i r).trans b))
    (F₀ i ∩ (t.passes z ρ (i-r) ((Nat.sub_le i r).trans b))ᶜ)
  rwa [← Set.inter_union_distrib_left,Set.union_compl_self,Set.inter_univ,m.full i b] at e

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
