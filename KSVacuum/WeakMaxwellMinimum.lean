import KSVacuum.WeakMaxwellLimits
import KSVacuum.WeakMaxwellSource
import KSVacuum.WeakMaxwellCircle

/-!
# Exact minimum on any twisted finite time circle
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}
variable {d X Y : ℕ} {g f : Uneven.AxisMap d} {c γ J K B β : ℝ} {D : Responses g f c}
variable {r : ℕ} {u v : Uneven.AxisMap r} {E : Responses u v c} {C : ℝ}
variable {P : Mesh k N M T n m l}
variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
open Linearized
variable (s : PeriodicStep P D E C)
variable (Ω : GroupQ)

theorem Attained.assigned {Y : Edge n m l → ℍ} {A : Edge N M T → ℍ}
    (h : Attained P D E C Ω Y A) : (k:ℝ) * total D Ω A = total E Ω Y := by
  rw [total,← P.gather_sum,mul_sum]
  exact sum_congr rfl fun x _ => h.2.2.2 x

include s in
theorem PeriodicStep.minimum (Y : Edge n m l → ℍ) (sk : Linearized.Skew Y) :
    IsLeast ((fun A => (k:ℝ) * total D Ω A) ''
      {A | Linearized.Skew A ∧ read P Ω A = Y}) (total E Ω Y) := by
  obtain ⟨A,a⟩ := s.attained Ω Y sk
  refine ⟨⟨A,⟨a.1,a.2.1⟩,a.assigned Ω⟩,?_⟩
  rintro _ ⟨W,⟨w,e⟩,rfl⟩
  rw [← e]
  exact s.lower_twist Ω W w

open QuotientVolume
variable {Q : Mesh k N N T n n l} (step : PeriodicStep Q D E C)

include step
theorem PeriodicStep.circle_minimum (Y : Circle.Data n l) :
    IsLeast ((fun A => (k:ℝ) * total D Ω (fromCircle A)) ''
      {A : Circle.Data N T | readCircle Q Ω A = Y}) (total E Ω (fromCircle Y)) := by
  obtain ⟨A,a⟩ := step.attained Ω (fromCircle Y) (fromCircle_skew Y)
  refine ⟨⟨toCircle A,?_,?_⟩,?_⟩
  · change readCircle Q Ω (toCircle A) = Y
    rw [readCircle,fromCircle_to A a.1,a.2.1,toCircle_from]
  · change (k:ℝ) * total D Ω (fromCircle (toCircle A)) = _
    rw [fromCircle_to A a.1]
    exact a.assigned Ω
  rintro _ ⟨W,w,rfl⟩
  change readCircle Q Ω W = Y at w
  rw [← w,fromCircle_read]
  exact step.lower_twist Ω _ (fromCircle_skew W)

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
