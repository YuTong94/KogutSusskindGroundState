import KSVacuum.MicroHeatBall

/-!
# Comparing both bridge halves under repeated killing
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

variable {s : ℝ} (hs : 0 < s)
include hs

theorem killed_midpoint (D : Set GroupQ) (n : ℕ) (p q : GroupQ) :
    killed D s (n+n+1) p q =
      ∫ z in D, killed D s n p z * killed D s n q z ∂probability := by
  unfold killed
  rw [skeleton_join _ (oneLink_continuous hs) n n]
  unfold chain
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  exact congrArg (fun x => killed D s n p z * x) (killed_symmetric hs D n z q)

theorem free_midpoint (p q : GroupQ) :
    (∫ z, oneLink s p z * oneLink s q z ∂probability) = oneLink (2*s) p q := by
  simp_rw [oneLink_symmetric s q]
  rw [oneLink_add hs hs,two_mul]

theorem midpoint_loss {D : Set GroupQ} (hD : MeasurableSet D) (n : ℕ)
    (v : clock s n ≤ 1) (p q : GroupQ) :
    oneLink (2 * clock s n) p q - upperRatio * heatScale (clock s n) *
      (1 - surviving D s n p) - upperRatio * heatScale (clock s n) *
      (1 - surviving D s n q) ≤ killed D s (n+n+1) p q := by
  rw [killed_midpoint hs,← free_midpoint (clock_pos hs n)]
  have k := killed_continuous hs D n
  have d := clock_pos hs n
  have w := (clock_ge hs n).trans v
  exact restrict_join hD _ (continuous_first k p) (continuous_first k q)
    (oneLink_left d p) (oneLink_left d q)
    (killed_nonneg hs w D n p) (killed_upper hs D n v p) (oneLink_max d v p)
    (killed_nonneg hs w D n q) (killed_upper hs D n v q) (oneLink_max d v q)
    (oneLink_mass d p) (oneLink_mass d q)

theorem midpoint_ball {R : ℝ} (hr : 0 ≤ R) (n : ℕ) (v : 36 * clock s n ≤ 1)
    (a p q : GroupQ) (e : geodesic a p ≤ R/4) (f : geodesic a q ≤ R/4) :
    oneLink (2 * clock s n) p q - 4 * upperRatio * heatScale (clock s n) *
      endpointCost (clock s n) (R/4) ≤ killed (region a R) s (n+n+1) p q := by
  apply le_trans _ (midpoint_loss hs (region_measurable a R) n (by linarith) p q)
  have w := mul_nonneg upperRatio_pos.le (heatScale_pos (clock_pos hs n)).le
  linarith only [mul_le_mul_of_nonneg_left (region_survival hs hr n v a p e) w,
    mul_le_mul_of_nonneg_left (region_survival hs hr n v a q f) w]

end KSVacuum.Physical.PW.Micro
