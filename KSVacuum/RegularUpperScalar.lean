import KSVacuum.RegularUpperSpacetime
import KSVacuum.RegularUpperReady

/-!
# Separating the leading heat normalization from bounded scalar corrections
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart TreeChart TreeChart.Series
open Linearized Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms
open MeasureTheory.Measure
open scoped ENNReal
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β α A C μ ρ z S W E : ℝ}
  {U V : GridLevel X Y c B β} {G F : Entries}

variable {L H R θ D γ J K : ℝ}

open MicroSlice Physical.PW.Micro
namespace GridLevel
variable (U : GridLevel X Y c B β)

theorem correction_offset (b : 0 < z) (u : z ≤ 1) (d : 0 ≤ L)
    (f : Vert U.N U.M U.T → ℕ → ℝ)
    (h : ∀ x j, j < 4 → |f x j| ≤ L) :
    -(4 * L) * U.sites ≤ ∑ x, ∑ j ∈ Finset.range 4, z^j * f x j := by
  have g (x : Vert U.N U.M U.T) (j : ℕ) (hj : j ∈ Finset.range 4) :
      -L ≤ z^j * f x j := by
    have v : |z^j * f x j| ≤ L := by
      rw [abs_mul,abs_of_pos (pow_pos b _)]
      exact (mul_le_mul_of_nonneg_left (h x j (mem_range.mp hj)) (pow_nonneg b.le j)).trans
        (mul_le_of_le_one_left d (pow_le_one₀ b.le u))
    exact (abs_le.mp v).1
  refine le_trans ?_ (sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := Finset.range 4) fun j hj => g x j hj)
  simp only [sites,sum_const,card_range,card_univ,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

theorem scalar_offset (b : 0 < z) (hc : 0 < c) (v : 1 ≤ log (2/z)) (d : 0 ≤ L)
    (r : 2 * log (2 * heatScale (z*c)) * U.sites - L * U.sites ≤ R) :
    baseScalar z c * U.sites - R ≤ L * U.sites * log (2/z) := by
  have f := heatScale_pos (mul_pos b hc)
  have e : baseScalar z c ≤ 2 * log (2 * heatScale (z*c)) :=
    mul_le_mul_of_nonneg_left (log_le_log f (by linarith only [f])) zero_le_two
  have t := U.sites_nonneg
  exact le_trans (by linarith only [r,mul_le_mul_of_nonneg_right e t] :
    baseScalar z c * U.sites - R ≤ L * U.sites)
    (le_mul_of_one_le_right (mul_nonneg d t) v)

theorem scalar_allowance (b : 0 < z) (hc : 0 < c) (v : 1 ≤ log (2/z))
    (r : baseScalar z c * U.sites - R ≤ L * U.sites * log (2/z)) :
    upperScalar z c * U.sites - R ≤ (L + 2 * |log prefactor|) * U.sites * log (2/z) := by
  rw [upperScalar_eq b hc]
  have t := U.sites_nonneg
  have e := le_mul_of_one_le_right (show 0 ≤ 2 * |log prefactor| * U.sites by positivity) v
  linarith only [e,r,mul_le_mul_of_nonneg_right (le_abs_self (log prefactor)) t]

end GridLevel

end KSVacuum.Haar.Forest.Rect.Mesh
