import KSVacuum.MicroHeatLimit
import KSVacuum.MicroHeatSpatialMotion

/-!
# The continuous dyadic limit for the rectangular spatial magnetic action
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Forest.Rect
open Function (uncurry)

theorem corner_gap (a b c d A B C D : GroupQ) :
    |dist (a*b) (c*d) - dist (A*B) (C*D)| ≤
      (geodesic a A + geodesic b B + geodesic c C + geodesic d D)/2 := by
  have e := dist_triangle (a*b) (A*B) (c*d)
  have f := dist_triangle (c*d) (C*D) (A*B)
  have g := dist_triangle (A*B) (a*b) (C*D)
  have h := dist_triangle (C*D) (c*d) (a*b)
  rw [dist_comm (c*d) (A*B),dist_comm (C*D) (A*B)] at f
  rw [dist_comm (A*B) (a*b),dist_comm (a*b) (C*D)] at g
  rw [dist_comm (C*D) (c*d),dist_comm (c*d) (a*b)] at h
  apply abs_le.mpr
  constructor <;> linarith only [e,f,g,h,join_dist a A b B,join_dist c C d D,
    (geodesic_chord a A).1,(geodesic_chord b B).1,
    (geodesic_chord c C).1,(geodesic_chord d D).1]

theorem four_links_lipschitz (a b c d A B C D : GroupQ) :
    |dist (a*b) (c*d)^2 - dist (A*B) (C*D)^2| ≤
      2 * (geodesic a A + geodesic b B + geodesic c C + geodesic d D) := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
  have u := add_le_add (dist_max (a*b) (c*d)) (dist_max (A*B) (C*D))
  exact (mul_le_mul u (corner_gap a b c d A B C D) (abs_nonneg _) (by norm_num)).trans_eq
    (by ring)

variable {N M : ℕ} [NeZero N] [NeZero M]

theorem spatial_lipschitz (P Q : SpatialEdge N M → GroupQ) :
    |spatialPotential P - spatialPotential Q| ≤ 8 * displacement P Q := by
  let f := fun i => geodesic (P i) (Q i)
  have a (x : SpatialSite N M) :
      |spatialSquare (reprQ ∘ P) x - spatialSquare (reprQ ∘ Q) x| ≤
        2 * (f (x,.x) + f (x+spatialStep .x,.y) + f (x,.y) + f (x+spatialStep .y,.x)) := by
    simp only [spatialSquare,Function.comp_apply,← map_mul,← dist_repr]
    exact four_links_lipschitz _ _ _ _ _ _ _ _
  rw [spatialPotential,spatialPotential,ambientPotential,ambientPotential,← mul_sub,
    abs_mul,abs_of_pos zero_lt_two,← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun x _ => a x)) zero_le_two).trans_eq
  rw [← mul_sum,twice_incident]
  unfold f displacement
  ring

variable {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (small : 36*(a*s) ≤ 1)
include ha hs small

theorem spatial_limit :
    TendstoUniformly (fun n => uncurry (dyadicKernel a (@spatialPotential N M _ _) n s))
      (uncurry (kernelLimit a s spatialPotential)) atTop :=
  dyadic_limit ha hs small spatialPotential_continuous
    (fun Z => (spatialPotential_range Z).1) spatial_lipschitz

theorem spatial_continuous :
    Continuous (uncurry (kernelLimit a s (@spatialPotential N M _ _))) :=
  limit_continuous ha hs small spatialPotential_continuous
    (fun Z => (spatialPotential_range Z).1) spatial_lipschitz

end KSVacuum.Physical.PW.Micro
