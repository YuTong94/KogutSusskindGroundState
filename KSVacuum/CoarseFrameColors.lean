import KSVacuum.CoarseFrameNet

/-!
# A fixed number of classes with pairwise disjoint patches in each class
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.CoarseFrame

variable {N M T D : ℕ} [NeZero N] [NeZero M] [NeZero T] {S : Finset (Vert N M T)}

def palette := 9^3+1

theorem Sparse.color (b : Sparse D S) (h : 0 < D) :
    ∃ f : Vert N M T → Fin palette,
      ∀ x ∈ S, ∀ y ∈ S, Near (4*D) x y → f x = f y → x = y := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,Nat.succ_pos _⟩,by simp⟩
  | @insert x S hx ih =>
    have a := b.mono (subset_insert x S)
    obtain ⟨f,d⟩ := ih a
    have k : ((S.filter (Near (4*D) x)).image f).card <
        (univ : Finset (Fin palette)).card := by
      rw [card_univ,Fintype.card_fin]
      exact card_image_le.trans_lt ((a.packing h x).trans_lt (Nat.lt_succ_self _))
    obtain ⟨r,_,g⟩ := exists_mem_notMem_of_card_lt_card k
    let F := Function.update f x r
    have j (y) (hy : y ∈ S) : F y = f y :=
      Function.update_of_ne (show y ≠ x from fun e => hx (e ▸ hy)) r f
    have v (y) (hy : y ∈ S) (t : Near (4*D) x y) : F y ≠ F x := by
      rw [j y hy,show F x = r from Function.update_self ..]
      exact fun u => g (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,t⟩,u⟩)
    refine ⟨F,?_⟩
    intro y hy z hz t u
    rcases mem_insert.mp hy with rfl|p
    · rcases mem_insert.mp hz with rfl|q
      · rfl
      exact (v _ q t u.symm).elim
    rcases mem_insert.mp hz with rfl|q
    · exact (v _ p t.symm u).elim
    rw [j _ p,j _ q] at u
    exact d _ p _ q t u

theorem classes (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T] (h : 0 < D) :
    ∃ A : ℕ → Finset (Vert N M T),
      (∀ n, Sparse (4*D) (A n)) ∧ ∀ y, ∃ n < palette, ∃ x ∈ A n, Near D x y := by
  obtain ⟨S,b,v⟩ := net_exists N M T D
  obtain ⟨f,d⟩ := b.color h
  refine ⟨fun n => S.filter fun x => (f x).val = n,?_,?_⟩
  · intro n x hx y hy u
    obtain ⟨a,j⟩ := mem_filter.mp hx
    obtain ⟨c,t⟩ := mem_filter.mp hy
    exact d x a y c u (Fin.ext (j.trans t.symm))
  intro y
  obtain ⟨x,hx,u⟩ := v y
  exact ⟨_,(f x).isLt,x,mem_filter.mpr ⟨hx,rfl⟩,u⟩

end KSVacuum.Haar.Forest.Rect.CoarseFrame
