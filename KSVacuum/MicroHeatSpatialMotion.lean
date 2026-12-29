import KSVacuum.MicroHeatPotential
import KSVacuum.MicroHeatMetric

/-!
# Transferring the spatial potential to an intermediate configuration
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Forest.Rect

theorem four_squares {a b c d t u : ℝ} (h : 2*t ≤ 2*u+(a+b+c+d)) (p : 0 ≤ t) :
    t^2 ≤ 2*u^2 + 2*(a^2+b^2+c^2+d^2) := by
  have q := pow_le_pow_left₀ (mul_nonneg zero_le_two p) h 2
  nlinarith only [q,sq_nonneg (2*u-(a+b+c+d)),sq_nonneg (a-b),
    sq_nonneg (c-d),sq_nonneg (a+b-c-d)]

theorem four_links (a b c d A B C D : GroupQ) :
    dist (a*b) (c*d) ^2 ≤ 2 * dist (A*B) (C*D) ^2 +
      2 * (geodesic a A ^2 + geodesic b B ^2 + geodesic c C ^2 + geodesic d D ^2) := by
  apply four_squares _ dist_nonneg
  have e := dist_triangle (a*b) (A*B) (c*d)
  have f := dist_triangle (c*d) (C*D) (A*B)
  rw [dist_comm (c*d) (A*B),dist_comm (C*D) (A*B)] at f
  linarith only [e,f,join_dist a A b B,join_dist c C d D,
    (geodesic_chord a A).1,(geodesic_chord b B).1,
    (geodesic_chord c C).1,(geodesic_chord d D).1]

variable {N M : ℕ} [NeZero N] [NeZero M]

theorem twice_incident (f : SpatialEdge N M → ℝ) :
    (∑ x : SpatialSite N M,
      (f (x,.x) + f (x+spatialStep .x,.y) + f (x,.y) + f (x+spatialStep .y,.x))) =
      2 * ∑ e, f e := by
  have t (i j : Axis) :
      (∑ x : SpatialSite N M, f (x+spatialStep i,j)) = ∑ x, f (x,j) :=
    Equiv.sum_comp (Equiv.addRight (spatialStep i)) (fun x => f (x,j))
  have q (x : SpatialSite N M) : ∑ i : Axis, f (x,i) = f (x,.x) + f (x,.y) := by
    change (∑ i ∈ ({.x,.y} : Finset Axis), f (x,i)) = _
    rw [sum_pair (by decide : Axis.x ≠ .y)]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,t,t,Fintype.sum_prod_type f]
  simp_rw [q,sum_add_distrib]
  ring

theorem spatial_motion (P Q : SpatialEdge N M → GroupQ) :
    spatialPotential P ≤ 2*spatialPotential Q + 8*∑ e, geodesic (P e) (Q e) ^2 := by
  let f := fun e => geodesic (P e) (Q e) ^2
  have a (x : SpatialSite N M) :
      spatialSquare (reprQ ∘ P) x ≤ 2*spatialSquare (reprQ ∘ Q) x +
        2 * (f (x,.x) + f (x+spatialStep .x,.y) + f (x,.y) + f (x+spatialStep .y,.x)) := by
    simp only [spatialSquare,Function.comp_apply,← map_mul,← dist_repr]
    exact four_links _ _ _ _ _ _ _ _
  have b := sum_le_sum (s := univ) (fun x _ => a x)
  rw [sum_add_distrib,← mul_sum,← mul_sum,twice_incident] at b
  unfold spatialPotential ambientPotential
  unfold f at b
  linarith only [b]

end KSVacuum.Physical.PW.Micro
