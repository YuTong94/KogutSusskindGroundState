import KSVacuum.ComplexApproximation

/-!
# Uniform estimates for the rectangular reconstruction on all three components
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}


variable [NeZero m] [NeZero N] {g f : AxisMap k}
    (h : g.Regular m N) (p : f.Regular m N)

def volume (u : Channels N) := ∑ i, weight (u i)
def variation (k : ℕ) (u : Channels N) :=
  ∑ i, (weight (cdx k (u i)) + weight (cdy k (u i)))

theorem weight_nonneg (u : CPlane N) : 0 ≤ weight u := by unfold weight; positivity
theorem volume_nonneg (u : Channels N) : 0 ≤ volume u := sum_nonneg fun _ _ => weight_nonneg _
theorem variation_nonneg (u : Channels N) : 0 ≤ variation k u :=
  sum_nonneg fun _ _ => add_nonneg (weight_nonneg _) (weight_nonneg _)

include h p

theorem smooth_bound (u : Channels N) : volume (smooth g f m N u) ≤ 144 * volume u := by
  unfold volume
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [smooth_apply,weight_split,weight_split (u i),mul_add,re_complexify,im_complexify]
  exact add_le_add (filtered_upper h p _ _ _) (filtered_upper h p _ _ _)

theorem smooth_bound_diff (u : Channels N) :
    volume (smooth g f m N u - u) ≤ 7000 * variation k u + volume u / 100 := by
  unfold volume variation
  rw [mul_sum,sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [Pi.sub_apply,smooth_apply]
  exact approximate h p _ _ _

theorem smooth_gradient (D : ℂ) (v : CPlane N) :
    smooth g f m N (gradient k D v) =
      gradient k D (complexify (rect g f false false m N)
        (complexify (average g f false false N m) v)) := by
  rw [smooth,LinearMap.comp_apply,read_gradient h.toRepeats p.toRepeats,
    rectangular_gradient h p]

end KSVacuum.Uneven
