import KSVacuum.WeakSymbolOrdering
import KSVacuum.WeakQuotientPin
import KSVacuum.WeakQuotientObserve

/-!
# Exact transfer of all retained insertions to the measured quotient
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.RunPlan.FreeStep

open KSVacuum.QuotientVolume KSVacuum.QuotientVolume.Torus
variable (s : FreeStep) {k : ℕ}

open Weak Weak.Gaussian Hodge
open Fin.CommRing

variable [NeZero s.child] [NeZero s.parent] [NeZero s.pitch] [NeZero (s.parentClock k)]
    (e : 2 ∣ s.parent) (hk : 0 < k) (Ω : GroupQ)

local instance : NeZero (s.childClock k) :=
  ⟨(Nat.mul_pos (NeZero.pos (s.parentClock k)) s.pitch_pos).ne'⟩

omit [NeZero s.child] [NeZero s.parent] [NeZero s.pitch] in
theorem retained_sample {l K : ℕ} (p : s.parentClock k = l*K) (i : Fin l) :
    s.retainedTime (↑(i.val*K) : Fin (s.parentClock k)) =
      (↑(i.val*(K*s.pitch)) : Fin (s.childClock k)) := by
  have w : s.childClock k = l*(K*s.pitch) := by rw [childClock,p,Nat.mul_assoc]
  apply Fin.ext
  rw [s.retainedTime_val,sampled_time p i,sampled_time w i,Nat.mul_assoc]

theorem chart_pin {M : ℕ} (r : Plan s.parent M) {l K : ℕ}
    (p : s.parentClock k = l*K) (σ δ x : ℝ) (z : Circle.Angles s.child_pos (s.childClock k)) :
    planePin s.child_pos (.step s.division r) l (K*s.pitch) σ δ x z =
      planePin s.pos r l K σ δ x (s.chart e hk Ω z).1 := by
  unfold planePin linearPin
  apply congrArg (fun u : ℝ => σ * δ / (2*x) * u)
  apply Finset.sum_congr rfl
  intro i _
  have t := s.pin_quotient e hk Ω r (s.ordering e hk) (s.time_knots e hk) z
    (↑(i.val*K) : Fin (s.parentClock k))
  change Linear.B r (Coordinates.spatial s.pos (s.chart e hk Ω z).1 (↑(i.val*K))) =
    Linear.B (.step s.division r) (Coordinates.spatial s.child_pos z
      (s.retainedTime (↑(i.val*K) : Fin (s.parentClock k)))) at t
  rw [s.retained_sample p i] at t
  simp only [pinMass,t]

end KSVacuum.Haar.Forest.Rect.Mesh.RunPlan.FreeStep
