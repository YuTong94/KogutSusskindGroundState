import KSVacuum.RegularUpperSlice

/-!
# The Wilson action as a sum over observed intervals
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Physical.PW.Micro TreeChart.RegularAction
open scoped ENNReal
namespace MicroSlice
variable {N M T : ℕ} {a c θ : ℝ}
  (U : Edge N M T → GroupQ) (t : ZMod T) (x : SpatialSite N M) (i : Axis)

theorem axis_sum (f : Axis → ℝ) : ∑ i, f i = f .x + f .y := by
  rw [show (univ : Finset Axis) = {.x,.y} by decide,sum_pair (by decide)]

def sections (N M T : ℕ) : ZMod T × SpatialSite N M ≃ Vert N M T where
  toFun p := point p.2 p.1
  invFun v := (v.2.2,v.1,v.2.1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

variable [NeZero N] [NeZero M]

def intervalCost (P Q : SpatialEdge N M → GroupQ) :=
  spatialPotential P / 4 + (∑ e, dist (P e) (Q e)^2) / 2

theorem intervalCost_nonneg (P Q : SpatialEdge N M → GroupQ) : 0 ≤ intervalCost P Q :=
  add_nonneg (div_nonneg (spatialPotential_range P).1 (by norm_num))
    (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) zero_le_two)

theorem intervalCost_eq :
    intervalCost (plane U t) (back U t) =
      ∑ x : SpatialSite N M,
        (squareCost U (point x t) 0 1 + squareCost U (point x t) 0 2 +
          squareCost U (point x t) 1 2) := by
  rw [intervalCost,Fintype.sum_prod_type,spatialPotential,ambientPotential,mul_sum,
    Finset.sum_div,Finset.sum_div,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [space,axis_sum,time,time]
  change 2 * (2 * _) / 4 + (2 * squareCost U (point x t) 0 2 +
    2 * squareCost U (point x t) 1 2) / 2 = _
  ring

variable [NeZero T]

theorem wilson_split :
    wilson U = ∑ t : ZMod T, intervalCost (plane U t) (back U t) := by
  rw [wilson_eq,← Equiv.sum_comp (sections N M T),Fintype.sum_prod_type]
  exact sum_congr rfl fun t _ => (intervalCost_eq U t).symm

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
