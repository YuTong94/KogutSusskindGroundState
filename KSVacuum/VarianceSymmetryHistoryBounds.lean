import KSVacuum.VarianceSymmetryHistoryStep

/-!
# Pointwise logarithmic estimates in a form stable under positive integration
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
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ z S W E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

def historyExp (a : ℝ) := ENNReal.ofReal (exp a)

theorem historyExp_pos (a : ℝ) : 0 < historyExp a := ENNReal.ofReal_pos.mpr (exp_pos a)
theorem historyExp_ne (a : ℝ) : historyExp a ≠ ⊤ := ENNReal.ofReal_ne_top

theorem historyExp_add (a b : ℝ) : historyExp (a+b) = historyExp a * historyExp b := by
  rw [historyExp,historyExp,historyExp,exp_add,ENNReal.ofReal_mul (exp_pos _).le]

theorem historyExp_le {a b : ℝ} : historyExp a ≤ historyExp b ↔ a ≤ b := by
  rw [historyExp,historyExp,ENNReal.ofReal_le_ofReal_iff (exp_pos _).le,exp_le_exp]

theorem historyExp_log {p : ℝ≥0∞} (a : p ≠ ⊤) (b : 0 < p.toReal) :
    historyExp (log p.toReal) = p := by
  rw [historyExp,exp_log b,ENNReal.ofReal_toReal a]

theorem history_interval {p : ℝ≥0∞} {u : ℝ} (h : p ≠ ⊤) (t : 0 < p.toReal)
    (e : |log p.toReal - (S-u)| ≤ E) :
    p ∈ Set.Icc (historyExp (S-E) * historyExp (-u)) (historyExp (S+E) * historyExp (-u)) := by
  rw [Set.mem_Icc,← historyExp_add,← historyExp_add,← historyExp_log h t,
    historyExp_le,historyExp_le]
  rw [abs_le] at e
  constructor <;> linarith

namespace GridLevel
variable (U : GridLevel X Y c B β)

/-- The density is a Borel version, with a specified value even on the
boundary of the closed regular set. The total mass is not normalized. -/
structure Tracked (ρ z : ℝ) (G : Entries) (S E : ℝ) (φ : U.Links → ℝ≥0∞) : Prop where
  measurable : Measurable φ
  outside : ∀ x, x ∉ U.good ρ z → φ x = 0
  interval : ∀ x ∈ U.good ρ z, φ x ∈
    Set.Icc (historyExp (S-E) * U.weight G z x) (historyExp (S+E) * U.weight G z x)

variable {U} {φ : U.Links → ℝ≥0∞} {x : U.Links} (h : U.Tracked ρ z G S E φ)
include h

theorem Tracked.positive (a : x ∈ U.good ρ z) : 0 < φ x :=
  (historyExp_pos (S-E + -U.energy G z x)).trans_le (by
    rw [historyExp_add]
    exact (h.interval x a).1)

theorem Tracked.finite (a : x ∈ U.good ρ z) : φ x ≠ ⊤ :=
  ((h.interval x a).2.trans_lt
    (ENNReal.mul_lt_top (historyExp_ne _).lt_top (historyExp_ne (-U.energy G z x)).lt_top)).ne

theorem Tracked.log_bound (a : x ∈ U.good ρ z) :
    |log (φ x).toReal - (S-U.energy G z x)| ≤ E := by
  have b := h.interval x a
  change φ x ∈ Set.Icc (historyExp (S-E) * historyExp (-U.energy G z x))
    (historyExp (S+E) * historyExp (-U.energy G z x)) at b
  have p := ENNReal.toReal_pos (h.positive a).ne' (h.finite a)
  rw [Set.mem_Icc,← historyExp_add,← historyExp_add,
    ← historyExp_log (h.finite a) p,historyExp_le,historyExp_le] at b
  rw [abs_le]
  constructor <;> linarith

theorem Tracked.exact (a : x ∈ U.good ρ z) :
    φ x = historyExp (log (φ x).toReal) :=
  (historyExp_log (h.finite a) (ENNReal.toReal_pos (h.positive a).ne' (h.finite a))).symm

end GridLevel

end KSVacuum.Haar.Forest.Rect.Mesh
