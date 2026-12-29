import KSVacuum.RegularUpperPressureOrder
import KSVacuum.RegularUpperPressureScale

/-!
# Period-wise bracketing by two straight square plans
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open MicroSlice
namespace MicroSlice

/-- A common lower and upper square are sufficient even for nonsquare
spatial boxes. Temporal bounds are independent of the square sizes. -/
structure PeriodBand where
  minSide : ℕ
  maxSide : ℕ
  minTime : ℕ
  maxTime : ℕ

def PeriodBand.Fits (D : PeriodBand) (X Y T : ℕ) :=
  (D.minSide ≤ X ∧ D.minSide ≤ Y ∧ D.minTime ≤ T) ∧
  (X ≤ D.maxSide ∧ Y ≤ D.maxSide ∧ T ≤ D.maxTime)

def PeriodBand.Oscillates (D : PeriodBand) (a c E : ℝ) :=
  ∀ {X Y T X' Y' T' : ℕ} [NeZero X] [NeZero Y] [NeZero T]
    [NeZero X'] [NeZero Y'] [NeZero T'], D.Fits X Y T → D.Fits X' Y' T' →
    |pressure X Y T a c - pressure X' Y' T' a c| ≤ E

theorem PeriodBand.Oscillates.mono {D : PeriodBand} {a c E F : ℝ}
    (h : D.Oscillates a c E) (g : E ≤ F) : D.Oscillates a c F := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ u v
  exact (h u v).trans g

end MicroSlice

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open scoped ENNReal
variable {N q l m n j i : ℕ}
namespace RunPlan
variable {N' q' l' : ℕ} (a : RunPlan N q l m n j) (b : RunPlan N' q' l' m n j)
variable [NeZero N] [NeZero N'] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
variable {G : Entries} {α A ρ ρ' ξ : ℝ}


def periodBand (N N' l l' m n j : ℕ) : PeriodBand :=
  ⟨N,N',l*n*m^j,l'*n*m^j⟩

theorem boxPressure_eq [NeZero (l*n*m^j)] (x : N = q*m^j*n) (ξ : ℝ) :
    a.boxPressure hc sf r₀ small ξ = pressure N N (l*n*m^j) ξ c := by
  rw [boxPressure,pressure,a.initial_volume hc sf r₀ small x,
    GridLevel.site_count,(a.initial_counts hc sf r₀ small).1,
    (a.initial_counts hc sf r₀ small).2.1,(a.initial_counts hc sf r₀ small).2.2.1]
  change log (Z N N (l*n*m^j) ξ c) / _ = _
  congr 1
  ring

include a b in
theorem period_bracket {X Y T : ℕ} [NeZero X] [NeZero Y] [NeZero T]
    (x : N = q*m^j*n) (y : N' = q'*m^j*n) (p : Decreasing ξ c)
    (g : (periodBand N N' l l' m n j).Fits X Y T) :
    pressure X Y T ξ c ∈ Set.Icc (b.boxPressure hc sf r₀ small ξ)
      (a.boxPressure hc sf r₀ small ξ) := by
  have : NeZero (l*n*m^j) :=
    ⟨(Nat.mul_pos (Nat.mul_pos a.l_pos a.n_pos) (pow_pos a.m_pos j)).ne'⟩
  have : NeZero (l'*n*m^j) :=
    ⟨(Nat.mul_pos (Nat.mul_pos b.l_pos b.n_pos) (pow_pos a.m_pos j)).ne'⟩
  rw [a.boxPressure_eq hc sf r₀ small x,b.boxPressure_eq hc sf r₀ small y]
  exact ⟨p g.2.1 g.2.2.1 g.2.2.2,p g.1.1 g.1.2.1 g.1.2.2⟩

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
