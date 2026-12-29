import KSVacuum.RectGaugeRoot

/-!
# The anchored and residual components of the forest splitting in a new frame
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open StarBlock Atlas.ArrayChart
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (s : P.Star) (a : P.Slot) (e : P.Residual) (j : Fin 6)
  (w : Window k) (y : P.Residual → Color)

def farEnd (a : P.Slot) :=
  if a.2.2 then (P.childEdge a).1 else tip (P.childEdge a)

def onSlots (X : P.Slot → GroupQ) (a : P.Slot) :=
  (H a.1.val)⁻¹ * X a * P.rootFrame H (P.farEnd a)

def onFree (R : P.Residual → GroupQ) (e : P.Residual) :=
  (P.rootFrame H e.val.val.1)⁻¹ * R e * P.rootFrame H (tip e.val.val)

theorem transposed_link (e : Edge N M T) (b : Bool) (Z : GroupQ) (u : Vert n m l)
    (h : (if b then tip e else e.1) = P.anchor u) :
    (if b then ((P.rootFrame H e.1)⁻¹ * Z * P.rootFrame H (tip e))⁻¹
      else (P.rootFrame H e.1)⁻¹ * Z * P.rootFrame H (tip e)) =
    (H u)⁻¹ * (if b then Z⁻¹ else Z) * P.rootFrame H (if b then e.1 else tip e) := by
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at h ⊢
  · rw [h,P.rootFrame_anchor]
  rw [h,P.rootFrame_anchor,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem child_first :
    (if a.2.2 then tip (P.childEdge a) else (P.childEdge a).1) = P.anchor a.1.val := by
  rcases a with ⟨v,i,b⟩
  cases b
  · rfl
  exact reverse_tip _ _

theorem pivot_frame :
    P.pivot (changeFrame V H) = P.onSlots H (P.pivot V) := by
  funext z
  simp only [pivot,separate_eq,P.fixed_frame]
  exact P.transposed_link H _ _ _ _ (P.child_first z)

theorem origin_frame :
    P.origin (changeFrame V H) = P.onFree H (P.origin V) := by
  funext z
  simp only [origin,separate_eq,P.fixed_frame,onFree]

theorem move_slots :
    (P.separate (changeFrame U (P.rootFrame H))).2.1 = P.onSlots H (P.separate U).2.1 := by
  funext z
  simp only [separate_eq,P.child_fixed_frame]
  exact P.transposed_link H _ _ _ _ (P.child_first z)

theorem move_free :
    (P.separate (changeFrame U (P.rootFrame H))).2.2 = P.onFree H (P.separate U).2.2 := by
  funext z
  simp only [separate_eq,P.child_fixed_frame,onFree]

theorem move_tree (h : (P.separate U).1 = 1) :
    (P.separate (changeFrame U (P.rootFrame H))).1 = 1 := by
  rw [P.separate_eq] at h ⊢
  funext t
  have b : P.forest.gauge (P.routing.oriented U) t.val = 1 := congrFun h t
  change P.forest.gauge (P.routing.oriented (P.routing.act U (P.rootFrame H))) t.val = 1
  rw [P.routing.gauge_act,b,P.rootFrame_root,mul_one,inv_mul_cancel]

end KSVacuum.Haar.Forest.Rect.Mesh
