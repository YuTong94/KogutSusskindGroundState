import KSVacuum.WeakMaxwellTerms
import KSVacuum.WeakMaxwellContinuous
import KSVacuum.RectTensorComponents

/-!
# Recovering the full terminal matrix action from its paired words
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

variable [NeZero L] (s : Assignment D γ J K) (p : 0 < γ)

theorem eval_eq (read : List ℍ → ℍ)
    (q : Summable (fun i => (terms hl Ω z s p).F i (read ((terms hl Ω z s p).u i))
      (read ((terms hl Ω z s p).v i))))
    (m : ∀ x : Vert L L n, ∀ a, Moderate (root x) (routeData hl Ω z (root x) a read)) :
    (terms hl Ω z s p).eval read =
      ∑ x : Vert L L n, ∑ a, D.value (root x) (routeData hl Ω z (root x) a read) := by
  rw [Terms.eval,q.tsum_prod,tsum_fintype,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
  rw [Responses.value,pairing,Complex.re_tsum ((s.weight (root x)).pair_sum p (m x a) (m x a))]
  refine tsum_congr fun w => ?_
  simp [terms,pairF,firstRoute,secondRoute,Energy.Flow.term,routeData,tensorAt_apply]

theorem eval_linear : (terms hl Ω z s p).eval List.sum =
    ∑ x : Vert L L n, cell hl D Ω z (root x) := by
  let t := terms hl Ω z s p
  have b := terms_bounded hl Ω z s p (letter_le hl Ω z)
  have h := t.summable (f := List.sum) (norm_nonneg z)
    (fun i => (word_log (t.left i) (b.1 i)).2.1) (fun i => (word_log (t.right i) (b.2 i)).2.1)
  have m (x : Vert L L n) (a : Fin 3) :
      Moderate (root x) (routeData hl Ω z (root x) a List.sum) := by
    rw [route_linear]
    exact ((data_bounded ..).moderate _).sub ((tree_growth ..).moderate _)
  rw [eval_eq hl Ω z s p _ h m]
  exact sum_congr rfl fun x _ => sum_congr rfl fun a _ => route_read hl Ω z x a s p

theorem eval_clipped : (terms hl Ω z s p).eval clipped = classicalPart D (chartLinks hl Ω z) := by
  have h := bounded_summable (terms hl Ω z s p) clipped
    (fun w hw => (clipped_bounds.choose_spec.2 w hw).1)
  have m (x : Vert L L n) (a : Fin 3) :
      Moderate (root x) (routeData hl Ω z (root x) a clipped) := by
    rw [route_clipped]
    exact (Series.datum_bounded ..).moderate _
  rw [eval_eq hl Ω z s p _ h m,classicalPart,Finset.sum_comm]
  simp only [route_clipped]

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
