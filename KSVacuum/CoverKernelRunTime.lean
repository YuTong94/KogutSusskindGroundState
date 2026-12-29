import KSVacuum.CoverKernelRunUniform

/-!
# Rate per unit physical time independent of the temporal count
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {N q l m n j i : ℕ}
open MeasureTheory
open scoped ENNReal

namespace RunPlan
variable [NeZero N] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
variable {G : Entries} {α A ρ : ℝ} {s : ℕ → ℝ}

/-- Physical time length from the terminal spacing and terminal count. -/
def duration (j l : ℕ) (c : ℝ) (s : ℕ → ℝ) := c * s (j+1) * l

/-- Physical scalar rate. The original scalar is given per unit time.
This definition takes no separate temporal count. -/
def perTime (u : RunPlan N q q m n j) (α A : ℝ) (G : Entries) (s : ℕ → ℝ) (R : ℝ) :=
  u.finalRate hc sf r₀ small α A G s (R * (c * s 0)) / (c * s (j+1))

variable {hc sf r₀ small}
variable {a : RunPlan N q l m n j} (d : a.Canonical hc sf r₀ small α A ρ G s)
include d

theorem Canonical.duration_start :
    duration j l c s = c * s 0 * ((a.run hc sf r₀ small).level 0).T := by
  have e := (a.run hc sf r₀ small).time_length d.actual.steps.spacing le_rfl
  rw [(a.terminal_counts hc sf r₀ small).2.2.1] at e
  calc
    _ = c * ((l:ℝ) * s (j+1)) := by unfold duration; ring
    _ = _ := by rw [e]; ring

theorem Canonical.scaled (start : 0 < s 0) (R : ℝ) :
    R * duration j l c s + ∑ i ∈ range (j+1), (a.run hc sf r₀ small).scalars α A G s i =
    a.square.perTime hc sf r₀ small α A G s R * duration j l c s := by
  have e := (a.run hc sf r₀ small).positive d.actual.steps.spacing start le_rfl
  calc
    _ = R * (c * s 0) * ((a.run hc sf r₀ small).level 0).T +
          ∑ i ∈ range (j+1), (a.run hc sf r₀ small).scalars α A G s i := by
      rw [d.duration_start,← mul_assoc]
    _ = _ := by
      rw [d.linear,perTime,duration,← mul_assoc _ (c*s (j+1)) (l:ℝ),
        div_mul_cancel₀ _ (mul_pos hc e).ne']

/-- A single terminal action and physical scalar rate apply at every
other allowed time period with the same input data. -/
theorem Canonical.shared (start : 0 < s 0) (R : ℝ) :
    ∃ F : Entries, ∃ S : ℝ,
      (a.run hc sf r₀ small).lists α A G (j+1) = F ∧
      R * duration j l c s + ∑ i ∈ range (j+1), (a.run hc sf r₀ small).scalars α A G s i =
        S * duration j l c s ∧
      ∀ {l' : ℕ} (b : RunPlan N q l' m n j), b.Canonical hc sf r₀ small α A ρ G s →
        (b.run hc sf r₀ small).lists α A G (j+1) = F ∧
        R * duration j l' c s + ∑ i ∈ range (j+1), (b.run hc sf r₀ small).scalars α A G s i =
          S * duration j l' c s :=
  ⟨_,_,d.tensor,d.scaled start R,fun {_} _ w => ⟨w.tensor,w.scaled start R⟩⟩

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
