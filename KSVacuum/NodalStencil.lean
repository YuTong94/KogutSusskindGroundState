import KSVacuum.CommutingLift

/-!
# The exact three-point stencil for the composed nodal average
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

namespace AxisMap
variable (g : AxisMap k)

def M (u : ℤ → ℝ) (j : ℤ) := avg (fun a => u (g.pos j a))

theorem sample_node (u : ℤ → ℝ) (j : ℤ) (a : Draw k) :
    g.node u (g.pos j a) = u j + delta u j * g.forward j a -
      delta u (j-1) * g.back j a := by
  have v := g.inside j a
  have p := (g.span (j-1)).1
  rw [sub_add_cancel] at p
  rw [back,forward]
  rcases le_total (g.t j) (g.pos j a) with h|h
  · rw [g.node_at u h v.2.le,rise_one g.admissible (x := g.pos j a - g.t (j-1)) (by omega)]
    ring
  rw [g.node_at u v.1.le (by rwa [sub_add_cancel]),rise_zero g.admissible
    (x := g.pos j a - g.t j) (by omega),delta,delta,sub_add_cancel]
  ring

theorem nodal (u : ℤ → ℝ) (j : ℤ) :
    g.M (g.node u) j = u j + delta u j * g.α j - delta u (j-1) * g.β j := by
  let : NeZero k := ⟨by have := g.large; omega⟩
  unfold M
  simp_rw [g.sample_node]
  rw [avg_sub,avg_add,avg_const,avg_scale,avg_scale,α,β]

theorem nodal_row (u : ℤ → ℝ) (j : ℤ) :
    g.M (g.node u) j =
      (1-g.α j-g.β j)*u j + g.α j*u (j+1) + g.β j*u (j-1) := by
  rw [g.nodal,delta,delta,sub_add_cancel]
  ring

end AxisMap
end KSVacuum.Uneven
