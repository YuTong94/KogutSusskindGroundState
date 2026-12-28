import KSVacuum.VariationSum

/-!
# Uniform first-order interpolation error on a periodic axis

The small mass term is the squared length mismatch. It can be absorbed
even after taking products, since the interpolation operators are bounded.
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}


variable [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p : f.Regular m N)

include h

theorem axis_approximation (e : Bool) (u : ZMod N → ℝ) :
    ∑ i, (g.resample e m N u i - u i)^2 ≤
      288 * ∑ i, (diff k u i)^2 + (∑ i, u i^2)/5000 := by
  have a : Function.Periodic (g.errors e (cycle u)) (N:ℤ) := by
    rw [AxisMap.cycle_error h.toRepeats]
    intro i
    simp only [cycle_period _ i]
  have b : Function.Periodic (fun i => cycle u i ^ 2) (N:ℤ) := fun i => by
    simp only [cycle_period u i]
  have c := sum_le_sum (s := univ) fun (j : ZMod m) _ => AxisMap.cell_error h e (cycle u) j.val
  rw [← h.count a,sum_add_distrib,← mul_sum,← sum_div,← h.count b,
    AxisMap.variation_sum h.toRepeats,AxisMap.cycle_error h.toRepeats] at c
  simpa only [cycle,Int.cast_natCast,ZMod.natCast_zmod_val,Pi.sub_apply] using c

theorem axis_poincare (u : ZMod N → ℝ) (z : g.read false N m u = 0) :
    ∑ i, u i^2 ≤ 289 * ∑ i, (diff k u i)^2 := by
  have a := axis_approximation h false u
  simp only [AxisMap.resample,LinearMap.comp_apply,z,map_zero,Pi.zero_apply,zero_sub,neg_sq] at a
  linarith only [a,show 0 ≤ ∑ i, u i^2 by positivity]

end KSVacuum.Uneven
