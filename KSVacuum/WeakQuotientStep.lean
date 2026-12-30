import KSVacuum.WeakQuotientRestore
import KSVacuum.WeakGaussianReduction
import KSVacuum.CoverKernelLayerCount

/-!
# The one-step layer law with the exact clock of a scheduled run
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.RunPlan.FreeStep

open KSVacuum.QuotientVolume KSVacuum.QuotientVolume.Circle
open KSVacuum.QuotientVolume.Interval Weak.Gaussian CircleLog
open scoped ENNReal
variable {α B c e : ℝ} (s : FreeStep) {k : ℕ} {p : Layer α B c e}
    {I J : Type} [Fintype I] [Fintype J]
    {a : Anchors s.child_pos s.pos} {w : a.Crossings}
    {τ : Fin (s.parentClock k) → Fin (s.parentClock k)} {R : Twist (s.parentClock k)}
    {b : Block.Data I J (a.Lost (s.parentClock k) s.pitch → ℝ)
      (Circle.Data s.child (s.childClock k)) (Circle.Data s.parent (s.parentClock k)) (Variables p k)}
    {read : Circle.Data s.child (s.childClock k) → Circle.Data s.parent (s.parentClock k)}

theorem jacobian (n : Fintype.card I = k*s.cells*s.parent^2)
    (q : p.cells = s.cells) (r : p.jac = s.jac) :
    (s.pitch:ℝ)^(24*Fintype.card I) = p.jac^(k*p.cells) := by
  rw [r,q,jac,← pow_mul,n]
  congr 1
  ring

/-- Both tree sections carry ordinary Euclidean volume. Layer and
cell counts are the scheduled ones at this step, including any
remainder in the spatial pitch. -/
theorem split_law (h : Anchors.Adapted w s.pitch_pos τ R b read)
    (n : Fintype.card I = k*s.cells*s.parent^2)
    (q : p.cells = s.cells) (r : p.jac = s.jac) :
    MeasurePreserving h.split MeasureTheory.volume (ENNReal.ofReal (p.jac^(k*p.cells)) •
      MeasureTheory.volume.prod MeasureTheory.volume) := by
  rw [← s.jacobian n q r]
  exact h.law

/-- The energy statement can be proved in forest gauge at fixed output,
with no Jacobian or angular-section conversion left to establish. -/
def reduction (h : Anchors.Adapted w s.pitch_pos τ R b read)
    (n : Fintype.card I = k*s.cells*s.parent^2)
    (q : p.cells = s.cells) (r : p.jac = s.jac)
    {O : Rotation (Fin 3)}
    {E : Angles s.child_pos (s.childClock k) → ℝ}
    {Q : Angles s.pos (s.parentClock k) → ℝ}
    {m : Angles s.pos (s.parentClock k) → Variables p k}
    (hm : Measurable m)
    (he : ∀ y z,
      E (sections s.child_pos (Interval.advance s.pitch_pos τ) (rotate R s.pitch)
        (b.restore s.pitch s.pitch_pos (Circle.representative s.pos y) z)).2 =
      Q y + Weak.Gaussian.energy p k O (z - m y)) :
    Reduction p k O E Q where
  split := h.split
  law := s.split_law h n q r
  shift := m
  measurable := hm
  energy x := by
    have t := he (h.split x).1 (h.split x).2
    have u := (h.split.symm_apply_apply x).symm.trans
      (h.lift (h.split x).1 (h.split x).2)
    exact (congrArg E u).trans t

end KSVacuum.Haar.Forest.Rect.Mesh.RunPlan.FreeStep
