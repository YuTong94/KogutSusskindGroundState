import KSVacuum.RectForestCount

/-!
# Oriented stars partition every parent link including both directions at short periods
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

variable {k n m l r N M T : ℕ}

abbrev Port := Fin 3 × Bool

/-- The Boolean is true for a negatively directed outgoing edge. -/
def outgoing (v : Vert n m l) (a : Port) : Edge n m l :=
  (if a.2 then v - step a.1 else v,a.1)

theorem forward_tip (v : Vert n m l) (i : Fin 3) :
    tip (outgoing v (i,false)) = v + step i := rfl

theorem reverse_tip (v : Vert n m l) (i : Fin 3) :
    tip (outgoing v (i,true)) = v := sub_add_cancel _ _

namespace Mesh
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l) (i : Fin 3)

abbrev Star := {v : Vert n m l // P.black v = true}
abbrev Slot := P.Star × Port

def parentEdge (s : P.Slot) := outgoing s.1.val s.2

def starSlot (e : Edge n m l) : P.Slot :=
  if h : P.black e.1 = true then (⟨e.1,h⟩,e.2,false)
  else (⟨tip e,by rw [tip,opposite]; simp [h]⟩,e.2,true)

theorem parent_slot (e : Edge n m l) : P.parentEdge (P.starSlot e) = e := by
  unfold starSlot
  split
  · rfl
  simp [parentEdge,outgoing,tip]

theorem slot_parent (s : P.Slot) : P.starSlot (P.parentEdge s) = s := by
  rcases s with ⟨⟨v,h⟩,i,b⟩
  cases b
  · simp [starSlot,parentEdge,outgoing,h]
  have a := P.opposite (v - step i) i
  rw [sub_add_cancel,h] at a
  have p : P.black (v - step i) = false := by simpa using a.symm
  simp [starSlot,parentEdge,outgoing,p,tip]

def stars : P.Slot ≃ Edge n m l where
  toFun := P.parentEdge
  invFun := P.starSlot
  left_inv := P.slot_parent
  right_inv := P.parent_slot

variable [NeZero n] [NeZero m] [NeZero l]

theorem star_count : Fintype.card P.Star * 2 = Fintype.card (Vert n m l) := by
  have a := Fintype.card_congr P.stars
  simp only [Slot,Port,Edge,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at a ⊢
  omega

end Mesh

end KSVacuum.Haar.Forest.Rect
