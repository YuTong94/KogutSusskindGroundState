import KSVacuum.RegularUpperHolderReal
import KSVacuum.RegularUpperHolderReflected
import KSVacuum.RegularUpperHolderLimits

/-!
# The equal-strip chessboard inequality for bounded measurable marks
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Matrix Schatten
namespace MicroSlice

theorem equal_trace {I : Type} [Fintype I] [DecidableEq I] (m : ℕ) [NeZero m]
    (A : ZMod (2*m) → Matrix I I ℝ) :
    cycleTrace A ≤ ∏ i, markedMass (A i) m ^ (1/((2*m:ℕ):ℝ)) := by
  refine cyclic_holder (t := fun _ => 1/((2*m:ℕ):ℝ))
    (fun i => marked_factor (A i) m le_rfl) (fun _ => by positivity) ?_
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_div_cancel₀]
  exact (Nat.cast_pos.mpr (NeZero.pos (2*m))).ne'

variable {Ω : Type} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]
  (m : ℕ) [NeZero m] {F : ZMod (2*m) → Ω → Ω → ℝ}

theorem equal_continuous (h : ∀ i, Continuous (Function.uncurry (F i))) :
    cycle μ (2*m) F ≤ ∏ i, repeated μ m (F i) ^ (1/((2*m:ℕ):ℝ)) := by
  refine le_of_tendsto_of_tendsto (trace_tendsto μ h)
    (tendsto_finsetProd univ fun i _ =>
      (repeated_tendsto μ m (h i)).rpow_const (.inr (by positivity))) ?_
  exact Eventually.of_forall fun n => equal_trace m (fun i => atomMatrix μ (planeApprox Ω n) (F i))

theorem equal_cycle (h : ∀ i, Mark (F i)) :
    cycle μ (2*m) F ≤ ∏ i, repeated μ m (F i) ^ (1/((2*m:ℕ):ℝ)) := by
  choose G g using fun i => (h i).approximate μ
  refine le_of_tendsto_of_tendsto (cycle_tendsto μ
    (Nat.le_mul_of_pos_right 2 (NeZero.pos m)) (G := fun n i => G i n) g)
    (tendsto_finsetProd univ fun i _ =>
      ((g i).repeated m).rpow_const (.inr (by positivity))) ?_
  exact Eventually.of_forall fun n => equal_continuous μ m (F := fun i => G i n)
    (fun i => (g i).continuous n)

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
