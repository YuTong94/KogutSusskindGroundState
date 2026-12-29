import KSVacuum.CoarseFrameOffsets

/-!
# A separated net with bounded local cardinality on arbitrary rectangular tori
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.CoarseFrame

variable {N M T D : ℕ} {S S' : Finset (Vert N M T)}

def Sparse (D : ℕ) (S : Finset (Vert N M T)) :=
  ∀ x ∈ S, ∀ y ∈ S, Near D x y → x = y

theorem Sparse.mono (b : Sparse D S) (t : S' ⊆ S) : Sparse D S' :=
  fun x hx y hy => b x (t hx) y (t hy)

theorem Sparse.more {x : Vert N M T} (b : Sparse D S) (t : ∀ y ∈ S, ¬Near D y x) :
    Sparse D (insert x S) := by
  intro y hy z hz d
  rcases mem_insert.mp hy with rfl|v
  · rcases mem_insert.mp hz with rfl|w
    · rfl
    exact (t _ w d.symm).elim
  rcases mem_insert.mp hz with rfl|w
  · exact (t _ v d).elim
  exact b _ v _ w d

variable [NeZero N] [NeZero M] [NeZero T]

theorem net_exists (N M T D : ℕ) [NeZero N] [NeZero M] [NeZero T] :
    ∃ S : Finset (Vert N M T), Sparse D S ∧ ∀ y, ∃ x ∈ S, Near D x y := by
  let A := univ.filter (Sparse (N := N) (M := M) (T := T) D)
  have a : A.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [Sparse]⟩⟩
  obtain ⟨B,h,g⟩ := A.exists_max_image Finset.card a
  have b := (mem_filter.mp h).2
  refine ⟨B,b,fun y => ?_⟩
  by_contra! z
  have n : y ∉ B := fun hy => z y hy (Near.refl y)
  have e := g (insert y B) (mem_filter.mpr ⟨mem_univ _,b.more z⟩)
  rw [card_insert_of_notMem n] at e
  omega

theorem Sparse.packing (b : Sparse D S) (h : 0 < D) (x : Vert N M T) :
    (S.filter (Near (4*D) x)).card ≤ 9^3 := by
  let A := S.filter (Near (4*D) x)
  have t (y : A) := offset_in (mem_filter.mp y.2).2
  have g : 0 < 4*D := by omega
  let f (y : A) := boxLabel g 4 (offset x y.val) (t y)
  have u : Function.Injective f := by
    intro y z e
    have k (i : Fin 3) : (offset x z.val i - offset x y.val i).natAbs ≤ D := by
      have v := same_label g (t z) (t y) (m := 4) e.symm i
      push_cast at v
      exact_mod_cast (show ((offset x z.val i - offset x y.val i).natAbs:ℝ) ≤ D by linarith)
    have r := arrive_diff x _ _ k
    rw [arrive_offset,arrive_offset] at r
    exact Subtype.ext (b _ (mem_filter.mp y.2).1 _ (mem_filter.mp z.2).1 r)
  simpa only [A,Fintype.card_coe,BoxCode,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective f u

end KSVacuum.Haar.Forest.Rect.CoarseFrame
