import KSVacuum.PatternPeriod

/-!
# Exact right inverses of the two averages on periodic data
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

namespace AxisMap
variable {g : AxisMap k} (h : g.Repeats m N)

namespace Repeats

include h in
theorem row (e : Bool) (u : ZMod m → ℝ) :
    Function.Periodic ((g.stencil e).row (cycle u)) (m:ℤ) := by
  intro j
  have a (x : ℤ) := (h.coefficients x).1
  have b (x : ℤ) := (h.coefficients x).2
  cases e <;> simp only [Stencil.row,stencil,Bool.false_eq_true,↓reduceIte,
    add_right_comm j (m:ℤ) 1,show j+(m:ℤ)-1 = j-1+m by ring,cycle_period u _,a,b]

variable [NeZero m]

include h in
theorem row_eq (e : Bool) (u : ZMod m → ℝ) :
    (g.stencil e).row (cycle u) = cycle ((g.stencil e).op m u) := by
  funext j
  rw [← reduce_cycle (h.row e u) j]
  simp [Stencil.row,cycle,Stencil.op]

end Repeats

def solve (g : AxisMap k) [NeZero m] (e : Bool) (u : ZMod m → ℝ) :=
  g.lift e (cycle ((g.stencil e).inverse m u))

namespace Repeats
variable [NeZero m]

include h in
theorem exact (e : Bool) (u : ZMod m → ℝ) :
    g.sample e (g.solve e u) = cycle u := by
  rw [solve,g.stencil_eq,h.row_eq,Stencil.solve]

include h in
theorem periodic (e : Bool) (u : ZMod m → ℝ) :
    Function.Periodic (g.solve e u) (N:ℤ) := h.lift _ _

end Repeats
end AxisMap
end KSVacuum.Uneven
