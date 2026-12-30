import KSVacuum.WeakHalfResidual
import KSVacuum.WeakMaxwellLower

/-!
# The retained physical action and its twisted Maxwell form use the same words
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

variable [NeZero L] {b x α A E S : ℝ} {G : Series.Entries}

def halfWords {m M : ℕ} (w : ChartScale m) {r : Plan L M}
    (s : Assignment D (Mesh.rateOf β) (Mesh.matrixPrice B β) K)
    (p : 0 < Mesh.rateOf β) (hb : 0 < b) (hu : b ≤ x) (hx : x ≤ 1) (ha : 0 < α)
    (h : Series.Admissible G α A)
    (q : Mesh.Round (chartLinks hl Ω z) (Mesh.threshold 1 b))
    (e : |S - Series.action D G b (chartLinks hl Ω z)| ≤ E)
    (hr : r.Large) (t : z ∈ domain hl r (finRotate n) (TerminalChart.twist Ω) b x)
    (angles : 4*Real.pi*(L:ℝ)^4*x^Weak.η ≤ w.d x)
    (len : wordPrice β B * Fintype.card (Vert L L n) ≤ w.C*R x^w.k)
    (cost : wordResidual α A B β E (Fintype.card (Vert L L n)) b
      (4*Real.pi*(L:ℝ)^4*x^Weak.η) ≤ w.remainder x/2) :
    HalfWords w b x S (F hl D b Ω z) where
  γ := RouteSlot L n
  t := terms hl Ω z s p
  length := (terms_budget hl Ω z s p).trans len
  bounded := terms_bounded hl Ω z s p (fun i => (domain_bound hl Ω z hr hb hu t i).trans angles)
  residual := (angular_residual hl Ω z s p hb (hu.trans hx) ha h q e
    (by have := hb.trans_le hu; positivity) (domain_bound hl Ω z hr hb hu t)).trans cost
  linear := by rw [F,eval_linear]

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
