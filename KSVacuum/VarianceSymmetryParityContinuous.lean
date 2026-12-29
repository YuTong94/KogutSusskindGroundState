import KSVacuum.VarianceSymmetryParityGeometry

/-!
# Joint continuity of the rectangular fiber and its Haar Jacobian
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart
open MeasureTheory.Measure
open scoped ENNReal
variable {k N M T n m l : ℕ} {δ : ℝ} (P : Mesh k N M T n m l)

variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l] (w : Window k)

variable {X : Type} [TopologicalSpace X]
  {V : X → Edge n m l → GroupQ} {y : X → P.Residual → Color}
  {H : X → P.Internal → GroupQ}
  (a : Continuous V) (b : Continuous y)
  (c : ∀ x, Curvature (V x) w.parent) (d : ∀ x, y x ∈ coords w.free P.Residual)

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem freeFactor_cont : Continuous freeFactor := by
  have t : Continuous (fun x : Color => √(x 0^2+x 1^2+x 2^2)/2) := by fun_prop
  exact continuous_const.mul ((continuous_sinc.comp t).pow 2)

include a b

theorem expand_param :
    Continuous (fun x => expand P.origin (V x,y x)) := by
  apply Continuous.prodMk a
  exact continuous_pi fun e =>
    (continuous_rotate.comp ((continuous_apply e).comp b)).mul
      ((continuous_apply e).comp (P.origin_cont.comp a))

include c d

theorem jacobi_param :
    Continuous (fun x => P.jacobi w.star P.pivot P.origin (V x,y x)) := by
  have h := (P.detWeight_cont _ _ P.pivot_cont (P.domain_fits w).2).comp_continuous
    (P.expand_param a b) (fun x => ⟨(V x,y x),⟨c x,d x⟩,rfl⟩)
  exact h.mul (continuous_finsetProd _ fun e _ =>
    freeFactor_cont.comp ((continuous_apply e).comp b))

theorem fields_param : Continuous (fun x => P.fields w (V x) (y x)) := by
  have h := (P.insert_cont _ _ P.pivot_cont (P.domain_fits w).2).comp_continuous
    (P.expand_param a b) (fun x => ⟨(V x,y x),⟨c x,d x⟩,rfl⟩)
  apply continuous_pi
  intro e
  by_cases j : P.routing.used e
  · simp only [P.fields_tree w e j]
    exact continuous_const
  by_cases r : P.reserved e
  · obtain ⟨q,rfl⟩ := (P.child_range _).mpr r
    have t := (continuous_apply q).comp h.fst
    simp only [Function.comp_def,insertReserved,inverseBranch,expand] at t
    by_cases bq : q.2.2 = true
    · simp only [P.fields_pivot w,bq,ite_true]
      exact t.inv
    simp only [P.fields_pivot w,bq]
    exact t
  let i : P.Residual := ⟨⟨e,j⟩,mt (P.starLink_iff _).mp r⟩
  change Continuous (fun x => P.fields w (V x) (y x) i.val.val)
  simp only [P.fields_free w i]
  exact (continuous_rotate.comp ((continuous_apply i).comp b)).mul
    ((continuous_apply i).comp (P.origin_cont.comp a))

theorem fiber_param (t : Continuous H) :
    Continuous (fun x => P.fiber (H x) w.star P.pivot P.origin (V x,y x)) := by
  have q (v : Vert N M T) : Continuous (fun x => P.forest.extend (H x) v) := by
    unfold Forest.Tree.extend
    split
    · exact (continuous_apply _).comp t
    exact continuous_const
  simp only [from_fields]
  exact continuous_pi fun i =>
    (((q i.1).inv.inv).mul ((continuous_apply i).comp (P.fields_param w a b c d))).mul
      (q (tip i)).inv

end KSVacuum.Haar.Forest.Rect.Mesh
