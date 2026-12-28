import KSVacuum.RadialSeed

/-!
# Independence of auxiliary variance bounds and support radii
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal KSVacuum.Haar InnerProductSpace
namespace KSVacuum.Atlas
open Initialization Initialization.Cells Haar
set_option maxRecDepth 6000

variable {S N : ℕ} (hn : 0 < N) (hS : 2 ≤ S) (hN : N ≤ S)

open Physical.Tensor
variable {d : ℝ}

variable {T : Residual N →ₗ[ℝ] Residual N} {R l u δ : ℝ}
  (h : LinkBox d) (k : Range T l u)

variable {R' l' u' : ℝ}

theorem amplitude_congr (k' : Range T l' u') : k.amplitude = k'.amplitude := by
  have e : k.factor = k'.factor := by ext; rfl
  unfold Range.amplitude Range.jac
  rw [e]

theorem packet_congr (k' : Range T l' u') {w : Window N R} {w' : Window N R'}
    (hw : w.cut = w'.cut) : w.packet h k = w'.packet h k' := by
  have e : w.profile k = w'.profile k' := by
    unfold Window.profile
    rw [hw,amplitude_congr k k']
  apply Lp.ext
  unfold Window.packet
  refine (h.transport_ae _ _).trans (Filter.EventuallyEq.trans ?_ (h.transport_ae _ _).symm)
  rw [e]

end KSVacuum.Atlas
