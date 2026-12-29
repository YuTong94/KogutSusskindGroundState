import KSVacuum.RectForestStar

/-!
# The reserved child coordinates correspond one-to-one with the parent links
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect

namespace Mesh
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l) (i : Fin 3)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]

def childEdge (s : P.Slot) := outgoing (P.anchor s.1.val) s.2

theorem no_neighbor (h : P.rooted x) : ¬P.rooted (x + step i) := by
  unfold rooted at h
  fin_cases i
  · have a := P.east.not_adjacent x.1 (by omega)
    simp [rooted,step,a]
  · have a := P.north.not_adjacent x.2.1 (by omega)
    simp [rooted,step,a]
  have a := P.time.not_adjacent x.2.2 (by omega)
  simp [rooted,step,a]

theorem on_anchor (s : P.Star) : P.onBlack (P.anchor s.val) := by
  refine ⟨P.at_anchor _,?_⟩
  rw [blackCell,cell_anchor]
  exact s.property

theorem reserved_child (s : P.Slot) : P.reserved (P.childEdge s) := by
  rcases s with ⟨v,i,b⟩
  cases b
  · exact Or.inl (P.on_anchor v)
  right
  rw [childEdge,reverse_tip]
  exact P.on_anchor v

theorem black_vertex (h : P.onBlack x) : ∃ s : P.Star, P.anchor s.val = x :=
  ⟨⟨P.parentCell x,h.2⟩,((P.anchor_iff x).mp h.1).symm⟩

theorem child_inj : Function.Injective P.childEdge := by
  rintro ⟨u,i,a⟩ ⟨v,j,b⟩ e
  obtain rfl : i = j := congrArg Prod.snd e
  have r := congrArg Prod.fst e
  cases a <;> cases b
  · have f : u = v := Subtype.ext (P.anchor_inj r)
    rw [f]
  · have q : P.anchor u.val + step i = P.anchor v.val := eq_sub_iff_add_eq.mp r
    exact (P.no_neighbor _ _ (P.at_anchor u.val) (q.symm ▸ P.at_anchor v.val)).elim
  · have q : P.anchor v.val + step i = P.anchor u.val := eq_sub_iff_add_eq.mp r.symm
    exact (P.no_neighbor _ _ (P.at_anchor v.val) (q.symm ▸ P.at_anchor u.val)).elim
  have f : u = v := Subtype.ext (P.anchor_inj (sub_left_inj.mp
    (show P.anchor u.val - step i = P.anchor v.val - step i from r)))
  rw [f]

theorem child_range (e : Edge N M T) : e ∈ Set.range P.childEdge ↔ P.reserved e := by
  constructor
  · rintro ⟨s,rfl⟩
    exact P.reserved_child _
  rintro (h|h)
  · obtain ⟨s,w⟩ := P.black_vertex _ h
    exact ⟨(s,e.2,false),by simp [childEdge,outgoing,w]⟩
  obtain ⟨s,w⟩ := P.black_vertex _ h
  exact ⟨(s,e.2,true),by simp [childEdge,outgoing,w,tip]⟩

end Mesh

end KSVacuum.Haar.Forest.Rect
