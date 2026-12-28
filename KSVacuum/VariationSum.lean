import KSVacuum.CellError

/-!
# Summing all three-cell windows without a minimum-period restriction
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}


namespace AxisMap
variable (g : AxisMap k)

variable {g} [NeZero m] [NeZero N] (h : g.Repeats m N)
include h

theorem shifted_sum (d : ℤ) {f : ℤ → ℝ} (hf : Function.Periodic f (N:ℤ)) :
    ∑ j : ZMod m, segment f (g.t (d+j.val)) (g.t (d+j.val+1)) =
      ∑ i : ZMod N, f i.val := by
  have q := partition_period (m := m) hf (fun j => g.t (d+j))
    (fun j => (g.increasing (by omega)).le) (by rw [add_zero,h.knot])
  simpa only [← add_assoc] using q

theorem triple_sum {f : ℤ → ℝ} (hf : Function.Periodic f (N:ℤ)) :
    ∑ j : ZMod m, segment f (g.t (j.val-1)) (g.t (j.val+1+1)) =
      3 * ∑ i : ZMod N, f i.val := by
  have a (j : ℤ) : segment f (g.t (j-1)) (g.t (j+1+1)) =
      segment f (g.t (-1+j)) (g.t (-1+j+1)) +
      segment f (g.t (0+j)) (g.t (0+j+1)) +
      segment f (g.t (1+j)) (g.t (1+j+1)) := by
    rw [segment_primitive _ (g.increasing.monotone (by omega)),
      segment_primitive _ (g.increasing.monotone (by omega)),
      segment_primitive _ (g.increasing.monotone (by omega)),
      segment_primitive _ (g.increasing.monotone (by omega)),
      show -1+j = j-1 by omega,sub_add_cancel,zero_add,add_comm 1 j]
    ring
  simp_rw [a]
  rw [sum_add_distrib,sum_add_distrib,shifted_sum h _ hf,shifted_sum h _ hf,shifted_sum h _ hf]
  ring

theorem variation_sum (u : ZMod N → ℝ) :
    16*k*∑ j : ZMod m, g.variation (cycle u) j.val =
      288*∑ i, (diff k u i)^2 := by
  have a : Function.Periodic (sqDelta (cycle u)) (N:ℤ) := by
    intro i
    simp only [sqDelta,delta,add_right_comm i (N:ℤ) 1,cycle_period u _]
  simp only [variation,← mul_sum,triple_sum h a]
  simp only [sqDelta,delta,cycle,Int.cast_natCast,Int.cast_add,Int.cast_one,
    ZMod.natCast_zmod_val,diff,mul_pow,← mul_sum]
  ring

theorem cycle_error (e : Bool) (u : ZMod N → ℝ) :
    g.errors e (cycle u) = fun i => (cycle (g.resample e m N u - u) i)^2 := by
  funext i
  rw [errors,resample,LinearMap.comp_apply]
  change _ = (cycle (g.interp e m N (g.read e N m u)) i - cycle u i)^2
  rw [h.interp_cycle,h.cover_read]

end AxisMap
end KSVacuum.Uneven
