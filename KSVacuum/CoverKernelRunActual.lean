import KSVacuum.CoverKernelRunMoves
import KSVacuum.RootedJetGridSteps

/-!
# The grid run, its allowed charts and its nominal spacings
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {N q l m n j i : ℕ}

namespace RunPlan
variable (a : RunPlan N q l m n j)
variable [NeZero N] {c B β : ℝ} (hc : 0 < c) (sf : scale c ≤ B)
  (r₀ : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)

/-- The entire list of physical transfers starts at the microscopic
identity stencil and has exactly one move for each chosen ratio. -/
def run : GridRun N N c B β (j+1) where
  level := a.level hc sf r₀ small
  move
    | 0, _ => a.startMove hc sf r₀ small
    | _i+1, h => a.laterMove hc sf r₀ small (Nat.lt_of_succ_lt_succ h)

theorem initial_pitch (e : 0 < j+1) : ((a.run hc sf r₀ small).move 0 e).k = n := rfl

theorem later_pitch (e : i+1 < j+1) : ((a.run hc sf r₀ small).move (i+1) e).k = m := rfl

theorem initial_counts :
    let U := (a.run hc sf r₀ small).level 0
    U.N = N ∧ U.M = N ∧ U.T = l*n*m^j ∧ U.d = 1 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem retained_counts (i : ℕ) :
    let U := (a.run hc sf r₀ small).level (i+1)
    U.N = q*m^(j-i) ∧ U.M = q*m^(j-i) ∧ U.T = l*m^(j-i) ∧ U.d = m^(min i j)*n :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem uses :
    (a.run hc sf r₀ small).Uses (standardWindows m a.m_pos) := by
  intro i e
  cases i with
  | zero => exact mem_standardWindows a.m_pos a.lower a.upper
  | succ i => exact mem_standardWindows a.m_pos le_rfl (a.lower.trans a.upper)

/-- Nominal lattice spacing indexed from the microscopic level. -/
def spacing (m n : ℕ) (z : ℝ) : ℕ → ℝ
  | 0 => z
  | i+1 => (m:ℝ)^i * n * z

theorem spacings (z : ℝ) : (a.run hc sf r₀ small).Spacings (spacing m n z) := by
  intro i e
  cases i with
  | zero => rw [a.initial_pitch,spacing,spacing,pow_zero,one_mul]
  | succ i => rw [a.later_pitch,spacing,spacing,pow_succ']; ring

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
