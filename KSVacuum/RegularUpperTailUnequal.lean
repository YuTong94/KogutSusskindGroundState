import KSVacuum.RegularUpperTailSelected
import KSVacuum.RegularUpperTailUnion

/-!
# From reflected maxima to single faces and full histories on an unequal grid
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

/-- The one-mark consequence of the repeated-array inequality.
Each repeated torus is free to have a different number of tiles. -/
def ArrayBound (ν : Measure (t.level 0).Links) (z : ℕ → ℝ) (ρ E : ℝ) (P : ℕ → ℝ) :=
  ∀ i, ∀ b : i ≤ n, ∀ f, ν.real (t.failed z ρ i b f) ≤ exp E * P i

variable (s : t.Spacings z) (p : 0 < z 0) (hρ : 0 < ρ)
  (g : 200 ≤ r) (k : 0 < δ) (v : 0 ≤ V₀) (e : UnequalCut δ V₀ E (z n))
  (peak : ∀ j ≤ n, PeakAt c B β ρ δ V₀ E r z D₀ j)
  (a : t.ArrayBound ν z ρ E D₀)
include s p hρ g k v e peak a

omit [IsFiniteMeasure ν] in
theorem unequal_faces : t.FaceBound z ρ (δ/2/2) ν := by
  have f (j : ℕ) (b : j ≤ n) : UnequalCut δ V₀ E (z j) :=
    e.smaller k v (t.positive s p b) (t.growing s p b le_rfl)
  intro i b y
  have h := peak_induction g k v p hρ f peak b
  refine (a i b y).trans ((mul_le_mul_of_nonneg_left h (exp_pos E).le).trans ?_)
  have w := t.positive s p b
  exact absorb_pressure ((f i b).2.2.trans
    (mul_le_mul_of_nonneg_right (by linarith only [k]) (rpow_nonneg w.le _)))

theorem unequal_history (q : z n ≤ 1) :
    ν.real (t.passes z ρ n le_rfl)ᶜ ≤
      faceLossPrice (δ/2/2/2) * (t.level n).sites * Scales.tail (δ/2/2/2) (z n) :=
  t.history_loss s p hρ (half_pos (half_pos k)) q
    (t.unequal_faces s p hρ g k v e peak a)

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
