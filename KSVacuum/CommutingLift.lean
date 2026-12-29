import KSVacuum.KnotCell

/-!
# Commuting nodal and longitudinal extensions on the cover

The nodal extension is constant near knots. The corresponding edge
density is a triangular pulse entirely inside a single interval.
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

def delta (u : ℤ → ℝ) (j : ℤ) := u (j+1) - u j

namespace AxisMap
variable (g : AxisMap k)

def node (u : ℤ → ℝ) (x : ℤ) :=
  u (g.cell x) + rise k (x-g.t (g.cell x)) * delta u (g.cell x)

def edge (u : ℤ → ℝ) (x : ℤ) :=
  bump k (x-g.t (g.cell x)) * u (g.cell x)

theorem node_knot (u : ℤ → ℝ) (j : ℤ) : g.node u (g.t j) = u j := by
  rw [node,g.cell_knot,sub_self,rise_zero g.admissible (by omega),zero_mul,add_zero]

theorem bump_zero (hk : 100 ≤ k) : bump k 0 = 0 := by
  rw [bump,rise_zero (Or.inr hk) (by omega),rise_zero (Or.inr hk) (by omega)]
  ring_nf

theorem node_at (u : ℤ → ℝ) (hl : g.t j ≤ x) (hh : x ≤ g.t (j+1)) :
    g.node u x = u j + rise k (x-g.t j) * delta u j := by
  rcases hh.eq_or_lt with rfl|e
  · have := (g.span j).1
    rw [g.node_knot,rise_one g.admissible (by omega),delta]; ring
  rw [node,g.cell_eq hl e]

theorem edge_at (hk : 100 ≤ k) (u : ℤ → ℝ) (hl : g.t j ≤ x) (hh : x ≤ g.t (j+1)) :
    g.edge u x = bump k (x-g.t j) * u j := by
  rcases hh.eq_or_lt with rfl|e
  · have := (g.span j).1
    rw [edge,g.cell_knot,sub_self,bump_zero hk,bump,rise_one g.admissible (by omega),
      rise_one g.admissible (by omega)]
    ring_nf
  rw [edge,g.cell_eq hl e]

theorem commute (u : ℤ → ℝ) (x : ℤ) :
    g.edge (delta u) x = k * delta (g.node u) x := by
  obtain ⟨l,h⟩ := g.cell_spec x
  rw [delta,g.node_at u (j := g.cell x) (by omega) (by omega),
    g.node_at u l h.le,edge,bump,add_sub_right_comm x 1 (g.t (g.cell x))]
  ring_nf

end AxisMap
end KSVacuum.Uneven
