import KSVacuum.CoverKernelRectBudget
import KSVacuum.CoverKernelMicroInitial
import KSVacuum.RegularUpperChessLaw

/-!
# Microscopic initial data shared across all rectangular periods
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

open Physical.PW.Micro MicroSlice

namespace RectPlan
section
variable (X Y T : ℕ) [NeZero X] [NeZero Y] [NeZero T]
variable {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)

def baseLevel : GridLevel X Y c B β where
  N := X
  M := Y
  T := T
  east_pos := inferInstance
  north_pos := inferInstance
  time_pos := inferInstance
  d := 1
  g := identityAxis
  f := identityAxis
  D := Classical.choice (responses (complete_unit hc sf r₀ small) hc)
  family := PeriodicGrid.unit_family hc sf r₀ small

theorem base_trace : (baseLevel X Y T hc sf r₀ small).TraceData := by
  let g := complete_unit hc sf r₀ small
  let D : Responses identityAxis identityAxis c := Classical.choice (responses g hc)
  exact ⟨g,hc,r₀,D.assignment g hc sf r₀ testable_unit⟩

def zero : GridRun X Y c B β 0 where
  level _ := baseLevel X Y T hc sf r₀ small
  move i b := (Nat.not_lt_zero i b).elim

end

/-- A single initial list and common prices, with only the extensive
constant depending on the microscopic rectangle. -/
structure Seed (B β τ D ρ c z H L y : ℝ) : Prop where
  pos : 0 < z
  bound : 36*(z*c) ≤ 1
  nonneg : 0 ≤ H
  start : ∃ (G : Entries) (S : ℝ), Series.Admissible G τ D ∧
    ∀ (X Y T : ℕ) [NeZero X] [NeZero Y] [NeZero T]
      (hc : 0 < c) (sf : scale c ≤ B) (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B),
      2*y ≤ X*z → 2*y ≤ Y*z → 2*y ≤ T*z →
      let U := baseLevel X Y T hc sf r₀ small
      U.Invariant G ∧
        U.InitialEstimate ρ z G (S * U.sites) H (MicroSlice.density (kernelLimit z c spatialPotential)) ∧
        baseScalar z c * U.sites - S * U.sites ≤ L * U.sites * log (2/z)

variable {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)

theorem base_law (X Y T : ℕ) [NeZero X] [NeZero Y] [NeZero T] (z : ℝ) :
    (baseLevel X Y T hc sf r₀ small).law (MicroSlice.density (kernelLimit z c spatialPotential)) =
      sampleLaw X Y T z c := rfl

end RectPlan

end KSVacuum.Haar.Forest.Rect.Mesh
