import KSVacuum.RegularUpperPressureHistory
import KSVacuum.RegularUpperInitial

/-!
# Pressure centered at the sum of the actual scalar terms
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

def pressureBudget (W : Finset (Σ k : ℕ, Window k)) (α A B β ρ H : ℝ) :=
  pressureCost α A (rateOf β) (matrixPrice B β) (correctionPrice α A)
    (4 * (H + windowCharge W α A B β ρ))

theorem pressureBudget_pos : 0 < pressureBudget W α A B β ρ H := pressureCost_pos

namespace GridRun
variable (t : GridRun X Y c B β n)

def leadingScalar (α A : ℝ) (G : Entries) (z : ℕ → ℝ) (R : ℝ) :=
  R + ∑ j ∈ range n, t.scalars α A G z j

variable {t} (s : t.WithMoments G α A ρ z) (u : t.Uses W)
  {φ : (t.level 0).Links → ℝ≥0∞} (m : Measurable φ) (d : 0 ≤ H)
  (h : (t.level 0).InitialEstimate ρ (z 0) G R H φ)
include s u m d h

theorem WithMoments.log_partition (f : (t.level 0).partition φ ≠ ⊤)
    (loss : ((t.level 0).law φ).real (t.passes z ρ n le_rfl)ᶜ ≤ 1/2) :
    |log ((t.level 0).partition φ).toReal - t.leadingScalar α A G z R| ≤
      pressureBudget W α A B β ρ H * (t.level n).sites * log (2 / z n) := by
  have a := s.iterates.restricted u (le_refl n) m d s.initial h
  have r := t.trace_data s.nonempty (le_refl n)
  have q := s.ready n le_rfl
  have b := t.positive s.iterates.steps.spacing s.initial (le_refl n)
  have g := (s.iterates.valid n le_rfl).2
  have v : 0 ≤ 4 * (H + windowCharge W α A B β ρ) * (t.level n).sites :=
    mul_nonneg (mul_nonneg (by norm_num) (add_nonneg d windowCharge_nonneg))
      (t.level n).sites_nonneg
  exact s.iterates.steps.log_partition m (le_refl n) a s.power b q.1 g r.positive r.assignment
    q.2.1 (mul_le_of_le_one_right v (pow_le_one₀ b.le q.1))
    (momentExponent_pos r.rate.positive).le (r.action s.power g b q) f loss

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
