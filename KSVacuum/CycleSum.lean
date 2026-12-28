import KSVacuum.ExactLift

/-!
# Partitioning the fine periodic sum into unequal cells
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

theorem zsum [NeZero N] (f : ℤ → ℝ) :
    ∑ j : ZMod N, f j.val = ∑ i ∈ range N, f i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => f i) N,
    ← (ZMod.finEquiv N).toEquiv.sum_comp (fun j => f j.val)]
  cases N with
  | zero => exact False.elim ((NeZero.ne 0) rfl)
  | succ n => rfl

theorem full_sum [NeZero N] {f : ℤ → ℝ} (h : Function.Periodic f (N:ℤ)) (x : ℤ) :
    segment f x (x+N) = ∑ j : ZMod N, f j.val := by
  rw [segment,add_sub_cancel_left,Int.toNat_natCast,
    ← zsum (N := N) (fun j => f (x+j))]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft (x:ZMod N)) (fun j => f j.val)]
  apply sum_congr rfl
  intro i _
  have e : ((x+(i.val:ℤ) : ℤ) : ZMod N) = x + i := by simp
  exact ((reduce_cycle h (x+i.val)).symm.trans (congrArg (fun z : ZMod N => f z.val) e))

namespace AxisMap.Repeats
variable {g : AxisMap k} (h : g.Repeats m N) [NeZero m] [NeZero N]

include h in
theorem count {f : ℤ → ℝ} (hf : Function.Periodic f (N:ℤ)) :
    ∑ j : ZMod N, f j.val =
      ∑ i : ZMod m, segment f (g.t i.val) (g.t (i.val+1)) := by
  rw [← full_sum hf (g.t 0), zsum (N := m) (fun i => segment f (g.t i) (g.t (i+1)))]
  have a (i : ℤ) : segment f (g.t i) (g.t (i+1)) =
      primitive f (g.t (i+1)) - primitive f (g.t i) := by
    rw [← telescope _ (g.increasing (show i < i+1 by omega)).le,delta_primitive]
  have e := sum_range_sub (fun i : ℕ => primitive f (g.t i)) m
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero] at e
  have u := h.knot 0
  rw [zero_add] at u
  simp_rw [a]
  rw [e,u,← telescope _ (by omega : g.t 0 ≤ g.t 0 + N),delta_primitive]

end AxisMap.Repeats
end KSVacuum.Uneven
