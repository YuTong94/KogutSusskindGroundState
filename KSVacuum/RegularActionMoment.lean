import KSVacuum.RegularActionLevel
import KSVacuum.RegularUpperRestricted

/-!
# Restricted exponential moment (24) at every level of a regular history
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series TreeChart.RegularAction
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open Finset Real
variable {X Y n i : ℕ} [NeZero X] [NeZero Y] {c B β α A C ρ : ℝ}
  {U V : GridLevel X Y c B β} (t : GridRun X Y c B β n)
  {G : Entries} {z : ℕ → ℝ}
variable {W : Finset (Σ k : ℕ, Window k)} {H R : ℝ}

def momentExponent (B : ℝ) := RegularAction.coefficient (8192*B)

def momentBudget (W : Finset (Σ k : ℕ, Window k)) (α A B β ρ H : ℝ) :=
  momentCost α A (rateOf β) (matrixPrice B β) (correctionPrice α A)
    (4 * (H + windowCharge W α A B β ρ))

theorem momentExponent_pos (h : 0 < B) : 0 < momentExponent B :=
  coefficient_pos (by positivity)

theorem momentBudget_pos : 0 < momentBudget W α A B β ρ H := momentCost_pos ..

namespace GridRun

structure WithMoments (G : Entries) (α A ρ : ℝ) (z : ℕ → ℝ) : Prop where
  iterates : t.Iterates G α A ρ z
  power : 0 < α
  initial : 0 < z 0
  nonempty : 0 < n
  ready : ∀ i ≤ n, ReadyBounds α A B β ρ (z i)

variable {t} (r : t.WithMoments G α A ρ z)
  (useW : t.Uses W) (e : i ≤ n)
  {φ : (t.level 0).Links → ℝ≥0∞} (m : Measurable φ) (d : 0 ≤ H)
  (start : ∀ x ∈ (t.level 0).good ρ (z 0), φ x ≠ ⊤ ∧ 0 < (φ x).toReal ∧
    |log (φ x).toReal - (R - (t.level 0).energy G (z 0) x)| ≤ H * (t.level 0).sites * z 0 ^ 4)
include r useW m d start

theorem WithMoments.partition_pos : 0 < (t.level 0).partition φ := by
  have a := r.iterates.restricted useW (Nat.zero_le n) m d r.initial start
  have s := t.trace_data r.nonempty (Nat.zero_le n)
  have h := r.ready 0 (Nat.zero_le n)
  exact r.iterates.steps.partition_pos m (Nat.zero_le n) a r.power r.initial h.1
    (r.iterates.valid 0 (Nat.zero_le n)).2 s.positive s.assignment h.2.1

include e in
theorem WithMoments.restricted :
    (∫⁻ x in t.passes z ρ i e, (t.level i).tilt (momentExponent B) (z i)
      (t.historyField i e x) ∂(t.level 0).law φ) ≤
        historyExp (momentBudget W α A B β ρ H * (t.level i).sites * log (2 / z i)) := by
  have a := r.iterates.restricted useW e m d r.initial start
  have s := t.trace_data r.nonempty e
  have h := r.ready i e
  have b := t.positive r.iterates.steps.spacing r.initial e
  have g := (r.iterates.valid i e).2
  have v : 0 ≤ 4 * (H + windowCharge W α A B β ρ) * (t.level i).sites :=
    mul_nonneg (mul_nonneg (by norm_num) (add_nonneg d windowCharge_nonneg))
      (t.level i).sites_nonneg
  exact r.iterates.steps.restricted_moment m e a r.power b h.1 g s.positive s.assignment h.2.1
    (mul_le_of_le_one_right v (pow_le_one₀ b.le h.1)) (s.action r.power g b h)

end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
