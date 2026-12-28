import KSVacuum.LiftDifference

/-!
# The periodic one-dimensional lifting estimate

Multiplying by 1/k gives the fine-space norm in coarse units.
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

namespace AxisMap
variable {g : AxisMap k} (h : g.Repeats m N)

theorem cell_bound (g : AxisMap k) (u : ℤ → ℝ) (e : Bool) (j : ℤ) :
    segment (cost k (g.lift e u)) (g.t j) (g.t (j+1)) ≤
      800000*k*(u j^2+u (j+1)^2) := by
  obtain ⟨l,b⟩ := g.span j
  let n := (g.t (j+1)-g.t j).toNat
  have a : n ≤ 2*k := by unfold n; omega
  have f (i : ℕ) (hi : i ∈ range n) :
      cost k (g.lift e u) (g.t j+i) ≤ 400000 * (u j^2+u (j+1)^2) := by
    rw [mem_range] at hi
    unfold n at hi
    exact g.cost_bound e u (by omega) (by omega)
  refine le_trans (sum_le_sum f) ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr a) (by positivity))
  push_cast
  exact le_of_eq (by ring)

namespace Repeats
variable [NeZero m] [NeZero N]

include h in
theorem extension_cost (e : Bool) (u : ZMod m → ℝ) :
    ∑ j : ZMod N, cost k (g.lift e (cycle u)) j.val ≤
      1600000*k*∑ i, u i^2 := by
  have a := h.lift u e
  have b : Function.Periodic (cost k (g.lift e (cycle u))) (N:ℤ) := by
    intro x
    rw [cost,cost,delta,delta,add_right_comm x (N:ℤ) 1,a _,a _]
  rw [h.count b]
  apply le_trans (sum_le_sum (s := Finset.univ) (fun (i : ZMod m) _ => g.cell_bound (cycle u) e i.val))
  have z : ∑ i : ZMod m, u (i+1)^2 = ∑ i, u i^2 :=
    Equiv.sum_comp (Equiv.addRight 1) (fun i => u i^2)
  simp only [cycle,Int.cast_add,Int.cast_one,Int.cast_natCast,ZMod.natCast_zmod_val,← mul_sum,
    sum_add_distrib,z]
  exact le_of_eq (by ring)

include h in
theorem sobolev (e : Bool) (u : ZMod m → ℝ) :
    ∑ j : ZMod N, cost k (g.solve e u) j.val ≤
      40000000*k*∑ i, u i^2 := by
  refine (h.extension_cost e _).trans ?_
  have z := (g.stencil e).inverse_bound u
  linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α := ℝ) k)]

end Repeats
end AxisMap
end KSVacuum.Uneven
