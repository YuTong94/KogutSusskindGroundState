import KSVacuum.RegularUpperTilePack

/-!
# Every coordinate of a grouped tiling occurs exactly once
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

namespace Packed

variable [NeZero m] {D : Cut N (2*(2*m)) (fun _ => a)}
  {E : Cut N (2*m) (fun _ => doubled a)} {r : Bool}

theorem exhaustive (g : Packed D E r) (j : ZMod (2*(2*m))) :
    ∃ i b, D.point j = E.point i + ↑(halfOffset a b) ∧ sign j = (b ^^ r) := by
  choose u p q using g
  let f : ZMod (2*m) × Bool → ZMod (2*(2*m)) := fun v => u v.1 v.2
  have d : Function.Injective f := by
    rintro ⟨i,b⟩ ⟨k,c⟩ h
    change u i b = u k c at h
    have e : b = c := by
      have z := q i b
      rw [h,q] at z
      cases b <;> cases c <;> cases r <;> first | rfl | contradiction
    subst c
    have l : E.point i = E.point k := by
      have v := p i b
      rw [h,p] at v
      exact (add_right_cancel v).symm
    have v : (⟨i,0⟩ : Σ _ : ZMod (2*m), Fin (doubled a + 1)) = ⟨k,0⟩ := by
      apply E.cover.injective
      change E.point i + ↑(0:ℕ) = E.point k + ↑(0:ℕ)
      rw [l]
    exact Prod.ext (congrArg Sigma.fst v) rfl
  have b : Fintype.card (ZMod (2*m) × Bool) = Fintype.card (ZMod (2*(2*m))) := by
    rw [Fintype.card_prod,Fintype.card_bool,ZMod.card,ZMod.card]
    ring
  obtain ⟨⟨i,t⟩,rfl⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨d,b⟩).surjective j
  exact ⟨i,t,p i t,q i t⟩

end Packed

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
