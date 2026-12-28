import KSVacuum.PlaneLift

/-!
# Gradient identities on the finite cycles
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

variable [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Repeats m N) (p : f.Repeats m N)

def diff (k : ℕ) (u : ZMod m → ℝ) (i : ZMod m) := k * (u (i+1) - u i)

omit [NeZero m] in
theorem diff_cycle (k : ℕ) (u : ZMod m → ℝ) :
    cycle (diff k u) = fun i => k * delta (cycle u) i := by
  ext i
  simp [cycle,diff,delta]

namespace AxisMap.Repeats
include h

omit [NeZero m] [NeZero N] in
theorem M_period {u : ℤ → ℝ} (a : Function.Periodic u (N:ℤ)) :
    Function.Periodic (g.M u) (m:ℤ) := by
  intro j
  simp only [M,h.sample,a _]

omit [NeZero N] in
theorem cover_M (u : ZMod N → ℝ) :
    cycle (g.read false N m u) = g.M (cycle u) := by
  ext i
  exact reduce_cycle (h.M_period (cycle_period u)) _

omit [NeZero N] in
theorem read_gradient (u : ZMod N → ℝ) :
    g.read true N m (diff k u) = diff 1 (g.read false N m u) := by
  funext j
  change g.L (cycle (diff k u)) j.val = _
  rw [diff_cycle,g.gradient,← h.cover_M,delta]
  simp [cycle,diff]

omit [NeZero N] in
theorem inverse_diff (u : ZMod m → ℝ) :
    (g.stencil true).inverse m (diff 1 u) = diff 1 ((g.stencil false).inverse m u) := by
  apply (g.stencil true).injective
  rw [Stencil.solve]
  let v := (g.stencil false).inverse m u
  have eq : g.M (g.node (cycle v)) = cycle u := h.exact false u
  funext j
  have a := h.row_eq true (diff 1 v)
  rw [← g.stencil_eq] at a
  change g.L (g.edge (cycle (diff 1 v))) = _ at a
  rw [diff_cycle] at a
  simp only [Nat.cast_one,one_mul] at a
  have b := funext (g.commute (cycle v))
  rw [b,g.gradient,eq] at a
  have z := congrFun a (j.val:ℤ)
  simp only [cycle,delta,Int.cast_natCast,Int.cast_add,Int.cast_one,ZMod.natCast_zmod_val] at z
  simpa only [diff,Nat.cast_one,one_mul] using z

theorem write_gradient (u : ZMod m → ℝ) :
    g.write true m N (diff 1 u) = diff k (g.write false m N u) := by
  funext j
  have z := congrFun (diff_cycle k (g.write false m N u)) (j.val:ℤ)
  rw [h.value] at z
  change g.write true m N (diff 1 u) j = _
  conv_lhs =>
    change g.edge (cycle ((g.stencil true).inverse m (diff 1 u))) j.val
    rw [h.inverse_diff,diff_cycle]
    simp only [Nat.cast_one,one_mul,g.commute]
  simp only [cycle,Int.cast_natCast,ZMod.natCast_zmod_val] at z
  exact z.symm

end AxisMap.Repeats
end KSVacuum.Uneven
