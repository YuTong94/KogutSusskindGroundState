import KSVacuum.RootedJetGridDecay

/-!
# The parent period condition follows from the terminal counts in either range
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
variable {X Y : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ : ℝ}
variable {n i j l : ℕ} (t : GridRun X Y c B β n)
open Finset
open Linearized
variable {W : Finset (Σ k : ℕ, Window k)} {ρ τ H : ℝ}
  {U V : GridLevel X Y c B β} (h : GridMove U V)
variable {D b : ℝ} {z : ℕ → ℝ} {G : Entries}
  (u : t.Uses W) (s : t.Spacings z) (p : 0 < z 0) (e : z n ≤ b)
attribute [local irreducible] physicalRate physicalCharge depthAt flatExponent uniformCap
open Real Hessian.Cover
variable {δ L x : ℝ} (a : 0 < δ) (d : 0 < L)

namespace GridRun
include u s p a d

theorem fixed (v : FixedPeriods W δ L b) (e : z n ≤ b)
    (r : (t.level n).Length (z n) δ) : t.Periods z L := by
  intro i f
  have h := t.positive s p f.le
  have k := t.parent_lengths u s p r f
  exact GridLevel.room (sharedLength_pos W a) d h k
    (v _ h ((t.growing s p f.le le_rfl).trans e))

theorem shrinking (v : ShrinkingPeriods W δ L x) (hx : 0 < x)
    (e : z n ≤ x / (Weak.R x)^2)
    (r : (t.level n).Length (z n) (δ*x)) : t.Periods z L := by
  intro i f
  have h := t.positive s p f.le
  have k := t.parent_lengths u s p r f
  exact GridLevel.room (sharedLength_pos W (mul_pos a hx)) d h k
    (v _ h ((t.growing s p f.le le_rfl).trans e))

end GridRun

theorem spacing_le_size (x : ℝ) (h : 1 ≤ Weak.R x) (e : 0 < x) :
    x / (Weak.R x)^2 ≤ x :=
  div_le_self e.le (one_le_pow₀ h)

end KSVacuum.Haar.Forest.Rect.Mesh
