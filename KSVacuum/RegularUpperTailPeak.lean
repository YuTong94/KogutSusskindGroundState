import KSVacuum.RegularUpperTailHypotheses

/-!
# A selected full failure on one reflected torus of an unequal grid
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

/-- A maximizing torus for the last spacing of this prefix. The list of
earlier maxima may come from unrelated rectangular periods. -/
structure Peak (ν : Measure (t.level 0).Links) (z : ℕ → ℝ) (ρ E : ℝ) (r J : ℕ)
    (P : ℕ → ℝ) (D : Set (t.level 0).Links) : Prop where
  count : (J : ℝ) = (t.level n).tiles
  large : 8 ≤ J
  full : ν.real D = P n ^ J
  many : ∀ x ∈ D, (t.level n).many ρ (z n) (t.historyField n le_rfl x)
  exception : r < n → ∀ j, ∀ b : j ≤ n, j ≤ n-r → ∀ f,
    ν.real (D ∩ t.failed z ρ j b f) ≤ P n ^ (J - 8) * (exp E * P j)

variable {J : ℕ}
  (s : t.Spacings z) (p : 0 < z 0) (hρ : 0 < ρ) (w : t.ShortFailure ν z ρ δ r)
  (h : t.Peak ν z ρ E r J D₀ D)
include s p hρ w h

/-- The unequal-grid recurrence. Only the pressure factor differs
from the equal-period estimate. -/
theorem peak_recursion :
    D₀ n ^ J ≤ exp (-δ * J * z n ^ (-Scales.q)) +
      if n ≤ r then 0 else
        ∑ j ∈ Finset.range (n-r+1),
          9 * (t.level j).sites * (D₀ n ^ (J-8) * (exp E * D₀ j)) := by
  have u := w n le_rfl D h.many
  rw [← h.count] at u
  split
  · rename_i a
    rw [earlier,ite_eq_left a,Set.inter_univ,h.full] at u
    rwa [add_zero]
  rename_i q
  have v := t.rejected s p hρ (Nat.sub_le n r) (D := D) (ν := ν)
    (D₀ := fun j => D₀ n ^ (J-8) * (exp E * D₀ j))
    (fun j hj f => h.exception (lt_of_not_ge q) j _ hj f)
  rw [earlier,ite_eq_right q] at u
  refine le_trans ?_ (add_le_add u v)
  have e := measureReal_union_le (μ := ν)
    (D ∩ t.passes z ρ (n-r) (Nat.sub_le n r))
    (D ∩ (t.passes z ρ (n-r) (Nat.sub_le n r))ᶜ)
  rwa [← Set.inter_union_distrib_left,Set.union_compl_self,Set.inter_univ,h.full] at e

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
