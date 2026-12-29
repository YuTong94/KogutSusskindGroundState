import KSVacuum.RegularUpperPressureRounding
import KSVacuum.RegularUpperPressureOscillation

/-!
# Simultaneous rounding of arbitrary rectangular periods
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open RunPlan MicroSlice

namespace MicroSlice.PeriodBand
variable (D : PeriodBand) (P : ℕ)

def rounded : PeriodBand :=
  ⟨roundBelow P D.minSide * P,roundAbove P D.maxSide * P,
    roundBelow P D.minTime * P,roundAbove P D.maxTime * P⟩

theorem cover {X Y T : ℕ} (p : 0 < P) (h : D.Fits X Y T) :
    (D.rounded P).Fits X Y T :=
  ⟨⟨(round_axis p _).1.trans h.1.1,(round_axis p _).1.trans h.1.2.1,
      (round_axis p _).1.trans h.1.2.2⟩,
    ⟨h.2.1.trans (round_axis p _).2.le,h.2.2.1.trans (round_axis p _).2.le,
      h.2.2.2.trans (round_axis p _).2.le⟩⟩

theorem enlarged (p : 0 < P)
    (x : 32*P ≤ D.minSide) (t : 32*P ≤ D.minTime)
    (e : D.minSide ≤ D.maxSide) (f : D.minTime ≤ D.maxTime) :
    D.minSide ≤ 2*(D.rounded P).minSide ∧ (D.rounded P).maxSide ≤ 2*D.maxSide ∧
    D.minTime ≤ 2*(D.rounded P).minTime ∧ (D.rounded P).maxTime ≤ 2*D.maxTime :=
  ⟨(enlarged_axis p x).1,(enlarged_axis p (x.trans e)).2,
    (enlarged_axis p t).1,(enlarged_axis p (t.trans f)).2⟩

theorem restrict {a c E : ℝ} (p : 0 < P)
    (h : (D.rounded P).Oscillates a c E) : D.Oscillates a c E := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ u v
  exact h (D.cover P p u) (D.cover P p v)

variable {m j : ℕ}

theorem rounded_plans (h : 100 ≤ m)
    (x : 32*m^(j+1) ≤ D.minSide) (t : 32*m^(j+1) ≤ D.minTime) :
    let S := m^(j+1)
    RunPlan (D.rounded S).minSide (roundBelow S D.minSide) (roundBelow S D.minTime) m m j ∧
    RunPlan (D.rounded S).maxSide (roundAbove S D.maxSide) (roundAbove S D.maxTime) m m j := by
  have e : 0 < m^(j+1) := pow_pos (by omega) _
  have z : 2 ∣ 32 := by decide
  exact ⟨straight_plan h (lt_of_lt_of_le (by decide) (below_size e x))
    (lt_of_lt_of_le (by decide) (below_size e t))
    (z.trans (below_multiple ..)) (z.trans (below_multiple ..)),
    straight_plan h (by unfold roundAbove; omega) (by unfold roundAbove; omega)
      (z.trans (above_multiple ..)) (z.trans (above_multiple ..))⟩

theorem rounded_eq (m j : ℕ) :
    let S := m^(j+1)
    D.rounded S = periodBand (D.rounded S).minSide (D.rounded S).maxSide
      (roundBelow S D.minTime) (roundAbove S D.maxTime) m m j := by
  dsimp [rounded,periodBand]
  simp only [pow_succ' m j,mul_assoc]

end MicroSlice.PeriodBand

end KSVacuum.Haar.Forest.Rect.Mesh
