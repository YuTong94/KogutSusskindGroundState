import KSVacuum.WeakTerminalEdges

/-!
# Separating the spacetime tree, its closing link and the free coordinates
-/

noncomputable section
open Finset MeasureTheory Real
open scoped Quaternion Classical
namespace KSVacuum.Weak.TerminalChart

open Haar Physical Coordinates
variable {L n : ℕ} (hl : 0 < L) (hn : 0 < n)

/-- The only root link not in this tree is the last temporal link. -/
abbrev Branches (L n : ℕ) := (Fin n × Haar.Branch L) ⊕ Fin (n-1)
abbrev Remain (hl : 0 < L) (n : ℕ) := Unit ⊕ Labels hl n
abbrev Address (hl : 0 < L) (n : ℕ) := Branches L n ⊕ Remain hl n

def branchBond (hl : 0 < L) : Branches L n → Bond L n
  | .inl (j,e) => (j,e.val.1,some e.val.2)
  | .inr j => (⟨j.val,j.isLt.trans_le (Nat.sub_le _ _)⟩,origin hl,none)

def residualBond (hl : 0 < L) (hn : 0 < n) : Remain hl n → Bond L n
  | .inl _ => (⟨n-1,Nat.sub_lt hn Nat.one_pos⟩,origin hl,none)
  | .inr (j,.inl e) => (j,e.val.1,some e.val.2)
  | .inr (j,.inr v) => (j,v.val,none)

def bond (hl : 0 < L) (hn : 0 < n) : Address hl n → Bond L n :=
  Sum.elim (branchBond hl) (residualBond hl hn)

def address (hl : 0 < L) (e : Bond L n) : Address hl n :=
  match e.2.2 with
  | some i => if h : onTree (e.2.1,i) then .inl (.inl (e.1,⟨(e.2.1,i),h⟩))
    else .inr (.inr (e.1,.inl ⟨(e.2.1,i),h⟩))
  | none =>
    if h : e.2.1 = origin hl then
      if u : e.1.val < n-1 then .inl (.inr ⟨e.1.val,u⟩) else .inr (.inl ())
    else .inr (.inr (e.1,.inr ⟨e.2.1,h⟩))

theorem bond_address (e : Bond L n) : bond hl hn (address hl e) = e := by
  obtain ⟨j,v,_|a⟩ := e
  · simp only [address]
    by_cases u : v = origin hl
    · subst v
      simp only [dite_true]
      split
      · rfl
      exact Prod.ext (Fin.ext (by simp only [bond,Sum.elim_inr,residualBond]; omega)) rfl
    rw [dite_eq_right u]
    rfl
  simp only [address]
  split <;> rfl

theorem address_bond (e : Address hl n) : address hl (bond hl hn e) = e := by
  rcases e with (⟨j,e⟩|j)|(_|⟨j,e|v⟩)
  · simp [bond,branchBond,address,e.property]
  · simp [bond,branchBond,address,j.isLt]
  · simp [bond,residualBond,address]
  · simp [bond,residualBond,address,e.property]
  simp [bond,residualBond,address,v.property]

def coordinates : Address hl n ≃ Bond L n :=
  ⟨bond hl hn,address hl,address_bond hl hn,bond_address hl hn⟩

end KSVacuum.Weak.TerminalChart
