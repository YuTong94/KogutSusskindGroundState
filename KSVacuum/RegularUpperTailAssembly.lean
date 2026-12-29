import KSVacuum.RegularUpperTailMarks
import KSVacuum.RegularUpperTailUnequal
import KSVacuum.RegularUpperTailTorus

/-!
# Applying the rectangular strip estimates in both parts of the second induction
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
  {ν : Measure (t.level 0).Links} {D : Set (t.level 0).Links}
  {K : ℝ} {J : ℕ} (a : 0 ≤ K) (d : ∀ j ≤ n, 0 ≤ D₀ j)
include a d

theorem peak_with_arrays (count : (J:ℝ) = (t.level n).tiles) (large : 8 ≤ J)
    (full : ν.real D = D₀ n ^ J)
    (many : ∀ x ∈ D, (t.level n).many ρ (z n) (t.historyField n le_rfl x))
    (blocks : r < n → ∀ j, ∀ b : j ≤ n, j ≤ n-r → ∀ f,
      RepeatedArray.Block (ν.real (D ∩ t.failed z ρ j b f)) (D₀ n) (D₀ j) K J) :
    t.Peak ν z ρ (14*K) r J D₀ D :=
  ⟨count,large,full,many,fun l j b y f =>
    (blocks l j b y f).bound a (d _ le_rfl) (d _ b)⟩

theorem array_faces (s : t.Spacings z) (p : 0 < z 0) (hρ : 0 < ρ)
    (g : 200 ≤ r) (k : 0 < δ) (v : 0 ≤ V₀) (e : UnequalCut δ V₀ (14*K) (z n))
    (peak : ∀ j ≤ n, PeakAt c B β ρ δ V₀ (14*K) r z D₀ j)
    (one : ∀ i, ∀ b : i ≤ n, ∀ f,
      RepeatedArray.Marked (ν.real (t.failed z ρ i b f)) (D₀ i) K 1) :
    t.FaceBound z ρ (δ/2/2) ν :=
  t.unequal_faces s p hρ g k v e peak (fun i b f => (one i b f).single a (d _ b))

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
