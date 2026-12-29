import KSVacuum.WeakMaxwellCurls
import KSVacuum.WeakMaxwellContinuous

/-!
# The trace bound for all three angular face differences at a fixed site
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

open Coordinates

def cost (t : Fin n) (v : Site) := ‖Hodge.curl (Coordinates.spatial hl z t) v‖^2 +
  ‖mixedAt hl Ω z t v .x‖^2 + ‖mixedAt hl Ω z t v .y‖^2

omit [NeZero n] in
theorem cost_sum (t : Fin n) :
    (layers hl (finRotate n) (spin Ω)).fieldCost z t =
      ∑ u : Sites L, cost hl Ω z t (liftSite u) := by
  simp only [Weak.Layers.fieldCost,Hodge.totalMass,Hodge.mass,siteSum,cost,
    sum_add_distrib,add_assoc]
  rfl

theorem local_trace (s : Assignment D γ J K) (t : Fin n) (v : Site) :
    cost hl Ω z t v ≤ 3*K * ∑ u ∈ hood (t.val,v), cell hl D Ω z (t.val,u) := by
  have e (a : Fin 3) :
      ‖(coord a (Hodge.curl (Coordinates.spatial hl z t) v) : ℂ)‖^2 +
      ‖(coord a (mixedAt hl Ω z t v .x) : ℂ)‖^2 +
      ‖(coord a (mixedAt hl Ω z t v .y) : ℂ)‖^2 ≤
      3*K * ∑ u ∈ hood (t.val,v), D.value (t.val,u) (data hl Ω z a) := by
    have p := s.face _ (data_bounded hl Ω z a) t.val v.1 v.2
    have h := p.1
    have b := p.2 (Slices.axis .x) (by decide)
    have c := p.2 (Slices.axis .y) (by decide)
    rw [curl_read] at h
    rw [mixed_read,norm_neg] at b c
    linarith only [h,b,c]
  have h := Finset.sum_le_sum (s := univ) (fun a _ => e a)
  simp only [sum_add_distrib,← Finset.mul_sum,coords _ (curl_skew hl z t v),
    coords _ (mixed_skew hl Ω z t v .x),coords _ (mixed_skew hl Ω z t v .y)] at h
  refine h.trans_eq ?_
  rw [Finset.sum_comm]
  rfl

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
