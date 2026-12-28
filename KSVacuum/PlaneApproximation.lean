import KSVacuum.RectangularOperators

/-!
# Two-axis approximation and a Poincaré inequality on the scalar kernel
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}


variable [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p : f.Regular m N)

include h in
theorem two_errors (e : Bool) (u v : ZMod N → ℝ) :
    ∑ i, (g.resample e m N v i - u i)^2 ≤
      24 * ∑ i, (v i-u i)^2 + 576 * ∑ i, (diff k u i)^2 + (∑ i, u i^2)/2500 := by
  let L := g.resample e m N
  have a (i : ZMod N) : (L v i - u i)^2 ≤ 2*(L (v-u) i)^2 + 2*(L u i-u i)^2 := by
    have t := AxisMap.twice_sum (L (v-u) i) (L u i-u i)
    rw [map_sub,Pi.sub_apply]
    rwa [map_sub,Pi.sub_apply,sub_add_sub_cancel] at t
  have b := sum_le_sum (s := univ) (fun i _ => a i)
  simp only [sum_add_distrib,← mul_sum] at b
  have q := AxisMap.resample_upper h e (v-u)
  simp only [Pi.sub_apply] at q
  unfold L at b
  linarith only [b,q,axis_approximation h e u]

include h p

theorem plane_approximation (a b : Bool) (u : Plane N) :
    mass (filtered g f a b m N u - u) ≤
      7000 * (mass (dx k u) + mass (dy k u)) + mass u/100 := by
  have x := sum_le_sum (s := univ) fun j _ =>
    two_errors h a (fun i => u i j) (fun i => f.resample b m N (u i) j)
  simp only [sum_add_distrib,← mul_sum,← sum_div] at x
  have y := sum_le_sum (s := univ) fun i _ => axis_approximation p b (u i)
  simp only [sum_add_distrib,← mul_sum,← sum_div] at y
  have w : mass (filtered g f a b m N u - u) ≤
      24 * ∑ i, ∑ j, (f.resample b m N (u i) j-u i j)^2 +
      576 * mass (dx k u) + mass u/2500 := by
    simp only [mass]
    conv_lhs => rw [sum_comm]
    conv_rhs =>
      lhs
      lhs
      rhs
      rw [sum_comm]
    conv_rhs =>
      lhs
      rhs
      rhs
      rw [sum_comm]
    conv_rhs =>
      rhs
      lhs
      rw [sum_comm]
    exact x
  have s : ∑ i, ∑ j, (f.resample b m N (u i) j-u i j)^2 ≤
      288 * mass (dy k u) + mass u/5000 := y
  have z (v : Plane N) : 0 ≤ mass v := by unfold mass; positivity
  linarith only [s,w,z u,z (dx k u),z (dy k u)]

theorem plane_poincare (u : Plane N) (a : average g f false false N m u = 0) :
    mass u ≤ 7100 * (mass (dx k u) + mass (dy k u)) := by
  have q := plane_approximation h p false false u
  rw [← rect_comp,a,map_zero,zero_sub,show mass (-u) = mass u by simp [mass]] at q
  linarith only [q,show 0 ≤ mass u by unfold mass; positivity]

end KSVacuum.Uneven
