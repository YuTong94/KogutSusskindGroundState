import KSVacuum.RootedJetGridCharges
import KSVacuum.VarianceSymmetryHistoryPush

/-!
# Uniform error on the actual pushforward of every restricted history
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
open Real
open scoped ENNReal
variable {z : ℕ → ℝ} (p : 0 < z 0)
  (a : i ≤ n) (uses : t.Uses W) {G : Entries} {R D : ℝ}
  (s : t.HistorySteps α A ρ z (t.lists α A G) (t.scalars α A G z) (t.charges α A ρ))
  {φ : (t.level 0).Links → ℝ≥0∞} (m : Measurable φ)
  (d₀ : 0 ≤ D)
  (in₀ : ∀ x ∈ (t.level 0).good ρ (z 0), φ x ≠ ⊤ ∧ 0 < (φ x).toReal ∧
    |log (φ x).toReal - (R - (t.level 0).energy G (z 0) x)| ≤ D * (t.level 0).sites * z 0 ^ 4)

theorem GridLevel.Tracked.enlarge {φ : U.Links → ℝ≥0∞} {S E H z : ℝ}
    (g : U.Tracked ρ z G S E φ) (e : E ≤ H) : U.Tracked ρ z G S H φ := by
  refine ⟨g.measurable,g.outside,fun x u => ?_⟩
  obtain ⟨l,r⟩ := g.interval x u
  exact ⟨(mul_le_mul_left (historyExp_le.mpr (sub_le_sub_left e S)) _).trans l,
    r.trans (mul_le_mul_left (historyExp_le.mpr (add_le_add_right e S)) _)⟩

include p a uses s m d₀ in₀ in
theorem GridRun.density :
    (t.level i).Tracked ρ (z i) (t.lists α A G i) (R + ∑ j ∈ range i, t.scalars α A G z j)
      (4 * (D + windowCharge W α A B β ρ) * (t.level i).sites * z i ^ 4)
      (t.historyDensity z ρ φ i a) := by
  have e := t.accumulated (W := W) (α := α) (A := A) (ρ := ρ)
    s.spacing p a uses d₀ le_rfl
  exact (s.tracked m (R := R) in₀ a).enlarge e

end KSVacuum.Haar.Forest.Rect.Mesh
