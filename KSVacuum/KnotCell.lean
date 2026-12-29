import KSVacuum.TentLeakage

/-!
# The unique half-open knot interval containing each fine site
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

namespace AxisMap
variable (g : AxisMap k)

theorem increasing : StrictMono g.t := by
  apply strictMono_int_of_lt_succ
  intro j
  have := (g.span j).1
  have := g.large
  omega

theorem gap (h : i ≤ j) : j-i ≤ g.t j - g.t i := by
  have h' : Monotone (fun z => g.t z - z) := by
    apply monotone_int_of_le_succ
    intro u
    have := (g.span u).1
    have := g.large
    omega
  have : g.t i - i ≤ g.t j - j := h' h
  omega

theorem cell_exists (x : ℤ) : ∃ j, g.t j ≤ x ∧ x < g.t (j+1) := by
  have upper : ∃ b, ∀ j : ℤ, g.t j ≤ x → j ≤ b := by
    refine ⟨max 0 (x-g.t 0),fun j h => ?_⟩
    by_cases z : 0 ≤ j
    · have := g.gap z; omega
    omega
  have lower : ∃ j, g.t j ≤ x := by
    let j := min 0 (x-g.t 0)
    have := g.gap (show j ≤ 0 from min_le_left _ _)
    exact ⟨j,by unfold j at *; omega⟩
  obtain ⟨j,a,b⟩ := Int.exists_greatest_of_bdd upper lower
  exact ⟨j,a,lt_of_not_ge fun h => by have := b (j+1) h; omega⟩

def cell (x : ℤ) := (g.cell_exists x).choose

theorem cell_spec (x : ℤ) : g.t (g.cell x) ≤ x ∧ x < g.t (g.cell x+1) :=
  (g.cell_exists x).choose_spec

theorem cell_eq (l : g.t j ≤ x) (h : x < g.t (j+1)) : g.cell x = j := by
  have a := g.cell_spec x
  have b := g.increasing.lt_iff_lt.mp (a.1.trans_lt h)
  have c := g.increasing.lt_iff_lt.mp (l.trans_lt a.2)
  omega

theorem cell_knot (j : ℤ) : g.cell (g.t j) = j :=
  g.cell_eq le_rfl (g.increasing (by omega))

theorem next_cell (x : ℤ) : g.cell (x+1) = g.cell x ∨
    x+1 = g.t (g.cell x+1) := by
  obtain ⟨a,b⟩ := g.cell_spec x
  by_cases e : x+1 = g.t (g.cell x+1)
  · exact Or.inr e
  exact Or.inl (g.cell_eq (by omega) (by omega))

end AxisMap
end KSVacuum.Uneven
