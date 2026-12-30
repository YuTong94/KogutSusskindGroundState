import KSVacuum.WeakMaxwellSeries
import KSVacuum.WeakMaxwellReadings

/-!
# Physical terminal words with a uniform coefficient budget
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Weak Weak.TerminalChart Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {L n : ℕ} [NeZero n] (hl : 0 < L) (Ω : GroupQ) (z : Coordinates.Space hl (Fin n))
variable {k X Y : ℕ} {g f : Uneven.AxisMap k} {c γ J K B β : ℝ} {D : Responses g f c}

variable [NeZero L]

def terms (s : Assignment D γ J K) (p : 0 < γ) : Terms (RouteSlot L n) where
  F := pairF D
  u := firstRoute (letter hl Ω z)
  v := secondRoute (letter hl Ω z)
  left _ := route_skew _ _ hl Ω z
  right _ := route_skew _ _ hl Ω z
  moment := moment_sum _ s p

theorem terms_bounded (s : Assignment D γ J K) (p : 0 < γ) {d : ℝ}
    (b : ∀ i, ‖letter hl Ω z i‖ ≤ d) : (terms hl Ω z s p).bounded d :=
  ⟨fun _ => route_bound _ _ hl Ω z b,fun _ => route_bound _ _ hl Ω z b⟩

theorem terms_budget (s : Assignment D (Mesh.rateOf β) (Mesh.matrixPrice B β) K)
    (p : 0 < Mesh.rateOf β) :
    (terms hl Ω z s p).M ≤ wordPrice β B * Fintype.card (Vert L L n) :=
  moment_le _ s p

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
