import KSVacuum.Regularity
import KSVacuum.Tree

/-!
# Counting the coordinates left by spatial tree gauge

The slots agree with the bottom row and vertical columns of the tree
used to define the angular coordinates.
-/

namespace KSVacuum.Haar
variable {N : ℕ}

abbrev Edge (N : ℕ) := Sites N × Axis

def onTree (e : Edge N) : Prop :=
  match e.2 with
  | .x => e.1.2.val = 0 ∧ e.1.1.val + 1 < N
  | .y => e.1.2.val + 1 < N

instance (e : Edge N) : Decidable (onTree e) := by unfold onTree; split <;> infer_instance

abbrev Branch (N : ℕ) := {e : Edge N // onTree e}
abbrev Free (N : ℕ) := {e : Edge N // ¬ onTree e}

def bottom (hn : 0 < N) (i : Fin (N-1)) : Branch N :=
  ⟨((⟨i.val,by omega⟩,⟨0,hn⟩),.x),by simp [onTree]; omega⟩

def vertical (a : Fin N) (i : Fin (N-1)) : Branch N :=
  ⟨((a,⟨i.val,by omega⟩),.y),by simp [onTree]; omega⟩

def branchEquiv (hn : 0 < N) : Fin (N-1) ⊕ (Fin N × Fin (N-1)) ≃ Branch N where
  toFun := Sum.elim (bottom hn) (fun p => vertical p.1 p.2)
  invFun := fun ⟨((a,b),i),h⟩ =>
    match i with
    | .x => .inl ⟨a.val,by simp [onTree] at h; omega⟩
    | .y => .inr (a,⟨b.val,by simp [onTree] at h; omega⟩)
  left_inv := by rintro (i | ⟨a,i⟩) <;> rfl
  right_inv := by
    rintro ⟨⟨⟨a,b⟩,i⟩,h⟩
    cases i
    · apply Subtype.ext
      have hb : b.val = 0 := h.1
      simp [bottom,Fin.ext_iff,hb]
    · rfl

theorem branch_count (hn : 0 < N) : Fintype.card (Branch N) + 1 = N^2 := by
  rw [← Fintype.card_congr (branchEquiv hn)]
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  have : N = N-1+1 := by omega
  nlinarith

theorem free_count (hn : 0 < N) : Fintype.card (Free N) = N^2 + 1 := by
  have he : Fintype.card (Edge N) = N*N*2 := by
    simp only [Edge,Sites,Fintype.card_prod,Fintype.card_fin]
    have h : Fintype.card Axis = 2 := by decide
    rw [h]
  have h := branch_count hn
  change Fintype.card {e : Edge N // ¬ onTree e} = _
  rw [Fintype.card_subtype_compl,he,← sq]
  unfold Branch at h
  omega

end KSVacuum.Haar
