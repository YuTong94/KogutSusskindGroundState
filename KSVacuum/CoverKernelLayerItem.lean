import KSVacuum.WeakSymbolOrdering
import KSVacuum.WeakMaxwellCompletion
import KSVacuum.WeakGaussianRotation

/-!
# Gaussian reduction of a physical step with any retained observable
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.RunPlan

open Uneven.Slab.Elliptic Exhaustion Energy.Flow
open Weak.Gaussian.Cells CircleLog CircleLog.Probe TreeChart

namespace FreeStep
open MeasureTheory QuotientVolume QuotientVolume.Torus
open scoped ENNReal
variable (s : FreeStep) (e : 2 ∣ s.parent) {k : ℕ} (hk : 0 < k)
  [NeZero s.child] [NeZero s.parent] [NeZero s.pitch] [NeZero (s.parentClock k)]

open Weak.Gaussian TreeChart.Twisted Matrix
variable {c α M δ D z B β : ℝ} {U V : Sheet c} {N : ℕ} [NeZero N]

/-- Closure-independent data of a numbered physical layer. -/
def item (U : Sheet c) (b : Fiber α M δ D (complexKernel (s.onSheet e U)))
    (hz : 0 < z) : Layer α M δ D where
  size := s.size
  H := s.onSheet e U
  control := b
  cells := s.cells
  period := s.period
  spacing := z
  pos := hz
  jac := s.jac
  det := s.jac_pos

/-- The actual zero-output quadratic form, evaluated in quotient coordinates. -/
def freeCost (U : Sheet c) (Ω : GroupQ) (y : s.Entries k → ℝ) :=
  circleCost U.form Ω (((s.geometry_aligned e hk).physical Ω (s.ordering e hk)).U
    s.pitch s.pitch_pos y)

def Image (U : Sheet c) (Ω : GroupQ) : Prop :=
  ∀ y : s.Entries k → ℝ, y ⬝ᵥ (CircleLog.spatial (k*s.cells) (rotation Ω) (s.onSheet e U) *ᵥ y) =
    2 * s.freeCost e hk U Ω y

theorem image_energy (b : Fiber α M δ D (complexKernel (s.onSheet e U))) (hz : 0 < z)
    (Ω : GroupQ) (u : s.Image e hk U Ω) (y : s.Entries k → ℝ) :
    Weak.Gaussian.energy (s.item e U b hz) k (rotation Ω) y = s.freeCost e hk U Ω y / z := by
  change 1/(2*z) * (y ⬝ᵥ (CircleLog.spatial (k*s.cells) (rotation Ω) (s.onSheet e U) *ᵥ y)) = _
  rw [u]
  field_simp

theorem reduce_item (a : Across s.child s.parent s.pitch N U V B β) (large : s.LargeEnough B β)
    (b : Fiber α M δ D (complexKernel (s.onSheet e U))) (hz : 0 < z)
    (Ω : GroupQ) (u : s.Image e hk U Ω)
    (P : Circle.Angles s.child_pos (s.childClock k) → ℝ)
    (Q : Circle.Angles s.pos (s.parentClock k) → ℝ)
    (pin : ∀ x, P x = Q (s.chart e hk Ω x).1) :
    Nonempty (Reduction (s.item e U b hz) k (rotation Ω)
      (fun x => F (n := s.parentClock k * s.pitch) s.child_pos U.form z Ω x + P x)
      (fun y => F (n := s.parentClock k) s.pos V.form (s.pitch*z) Ω y + Q y)) := by
  obtain ⟨_,v⟩ := s.exists_periodic e hk (s.grid_transition e hk a) large U.form V.form
  obtain ⟨R,m,h⟩ := (s.geometry_aligned e hk).completion Ω (s.ordering e hk) (s.time_knots e hk) v z
  refine ⟨⟨s.chart e hk Ω,s.chart_law e hk Ω,R,m,?_⟩⟩
  intro x
  refine (congrArg₂ (· + ·) (h x) (pin x)).trans ?_
  refine (add_right_comm _ _ _).trans ?_
  exact congrArg (_ + ·) (s.image_energy e hk b hz Ω u _).symm

end FreeStep

end KSVacuum.Haar.Forest.Rect.Mesh.RunPlan
