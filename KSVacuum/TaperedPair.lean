import KSVacuum.TaperedLink

/-!
# Second-order error on a two-link path under a varying taper
-/

noncomputable section
open Set NormedSpace
open scoped Quaternion
namespace KSVacuum.Bands.Geometry
open Haar

variable {r s t d e : ℝ} {u v : GroupQ}

theorem contract (hs : s ∈ Icc (0:ℝ) 1) (a : ℍ) : ‖s • a‖ ≤ ‖a‖ := by
  rw [norm_smul_of_nonneg hs.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hs.2

theorem pair_error (hu : ‖reprQ u - 1‖ ≤ r) (hv : ‖reprQ v - 1‖ ≤ r)
    (hs : s ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1) (he : e ∈ Icc (0:ℝ) 1)
    (h : |d-s| ≤ r) (k : |e-s| ≤ r) :
    ‖reprQ (taper d u * taper e v) - 1 - s • (reprQ (u*v) - 1)‖ ≤ 36*r^2 := by
  let a := reprQ (taper d u * taper e v) - 1
  let b := reprQ (u*v) - 1
  let x := d • logLink u + e • logLink v
  let y := logLink u + logLink v
  have m : ‖a-x‖ ≤ (2*r+2*r)^2 := by
    rw [show a = reprQ (taper d u) * reprQ (taper e v) - 1 by rw [← map_mul]]
    exact ((tapered hd hu).mul (tapered he hv)).error
  have n : ‖b-y‖ ≤ (2*r+2*r)^2 := by
    rw [show b = reprQ u * reprQ v - 1 by rw [← map_mul]]
    exact ((initial hu).mul (initial hv)).error
  have w : ‖x - s • y‖ ≤ 2*r^2+2*r^2 := by
    have f : x - s • y = (d • logLink u - s • logLink u) +
        (e • logLink v - s • logLink v) := by
      unfold x y
      rw [smul_add]; abel
    rw [f]
    exact (norm_add_le _ _).trans (add_le_add (slow hu h) (slow hv k))
  change ‖a - s • b‖ ≤ _
  rw [show a - s • b = (a-x)+(x-s • y)-s • (b-y) by rw [smul_sub s b y]; abel]
  exact (norm_sub_le _ _).trans (by
    linarith only [m,w, (contract hs _).trans n,norm_add_le (a-x) (x-s • y)])

end KSVacuum.Bands.Geometry
