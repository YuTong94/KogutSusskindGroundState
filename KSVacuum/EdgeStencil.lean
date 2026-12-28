import KSVacuum.IntervalPrimitive

/-!
# The longitudinal stencil is also strictly diagonally dominant
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

structure Stencil where
  diag : ℤ → ℝ
  floor : ∀ j, (3:ℝ)/5 ≤ diag j
  plus : ℤ → ℝ
  minus : ℤ → ℝ
  upper : ∀ j, plus j ∈ Set.Icc (0:ℝ) (1/5)
  lower : ∀ j, minus j ∈ Set.Icc (0:ℝ) (1/5)

def Stencil.row (p : Stencil) (u : ℤ → ℝ) (j : ℤ) :=
  p.diag j*u j + p.plus j*u (j+1) + p.minus j*u (j-1)

namespace AxisMap
variable (g : AxisMap k)

theorem longitudinal (u : ℤ → ℝ) (j : ℤ) :
    g.L (g.edge u) j = (1-g.α j-g.β (j+1))*u j + g.α (j+1)*u (j+1) +
      g.β j*u (j-1) := by
  have h : g.edge u = fun x => k * delta (g.node (primitive u)) x := by
    funext x
    rw [← g.commute,delta_primitive]
  rw [h,g.gradient,delta,g.nodal,g.nodal,delta_primitive,add_sub_cancel_right]
  have e : primitive u (j+1) - primitive u j = u j :=
    congrFun (delta_primitive u) j
  linarith only [e]

def stencil (edgeMode : Bool) : Stencil where
  diag j := 1-g.α j-g.β (if edgeMode then j+1 else j)
  floor j := by linarith [(g.alpha_bounds j).2,(g.beta_bounds (if edgeMode then j+1 else j)).2]
  plus j := g.α (if edgeMode then j+1 else j)
  minus := g.β
  upper _ := g.alpha_bounds _
  lower := g.beta_bounds

def lift (edgeMode : Bool) := if edgeMode then g.edge else g.node
def sample (edgeMode : Bool) := if edgeMode then g.L else g.M

theorem stencil_eq (e : Bool) (u : ℤ → ℝ) :
    g.sample e (g.lift e u) = (g.stencil e).row u := by
  funext j
  cases e
  · exact g.nodal_row u j
  exact g.longitudinal u j

end AxisMap
end KSVacuum.Uneven
