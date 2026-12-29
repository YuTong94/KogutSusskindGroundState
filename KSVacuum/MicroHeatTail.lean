import KSVacuum.MicroHeatBounds
import KSVacuum.MicroHeatSemigroup
import KSVacuum.MicroHeatCompose

/-!
# Exponential endpoint tails obtained by increasing the heat time
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Quadrature.Hopf

def endpointCost (T r : ℝ) := 216 * upperRatio * exp (-(1/8)*r^2/T)

theorem endpointCost_pos (T r : ℝ) : 0 < endpointCost T r :=
  mul_pos (mul_pos (by norm_num) upperRatio_pos) (exp_pos _)

theorem heatScale_ratio {s : ℝ} (hs : 0 < s) :
    heatScale s = 216 * heatScale (36*s) := by
  have a : √(36:ℝ) = 6 := by rw [show (36:ℝ) = 6^2 by norm_num,sqrt_sq (by norm_num)]
  rw [heatScale,heatScale,sqrt_mul (by norm_num : (0:ℝ) ≤ 36),a]
  field_simp
  ring

variable {s T r : ℝ} (hs : 0 < s) (u : s ≤ T) (v : 36*T ≤ 1) (hr : 0 ≤ r)
include hs u v hr

theorem enlarged (p q : GroupQ) (h : r ≤ geodesic p q) :
    oneLink s p q ≤ endpointCost T r * oneLink (36*s) p q := by
  have m : 0 < T := hs.trans_le u
  have d : 0 < 36*s := by positivity
  have e : -(1/4)*geodesic p q^2/s ≤ -(1/8)*r^2/T + -(9/2)*geodesic p q^2/(36*s) := by
    have a : r^2/T ≤ geodesic p q^2/s :=
      div_le_div₀ (sq_nonneg _) (by nlinarith only [hr,h]) hs u
    rw [show -(9/2)*geodesic p q^2/(36*s) = -(1/8)*(geodesic p q^2/s) by ring,
      show -(1/8)*r^2/T = -(1/8)*(r^2/T) by ring,
      show -(1/4)*geodesic p q^2/s = -(1/4)*(geodesic p q^2/s) by ring]
    linarith only [a]
  apply (oneLink_bounds hs (by linarith) p q).2.trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (oneLink_bounds d (by linarith) p q).1 (endpointCost_pos T r).le)
  rw [heatScale_ratio hs,endpointCost]
  have a := mul_le_mul_of_nonneg_left (exp_le_exp.mpr e)
    (mul_nonneg upperRatio_pos.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 216) (heatScale_pos d).le))
  rw [exp_add] at a
  exact a.trans_eq (by ring)

theorem endpoint_tail (p : GroupQ) {E : Set GroupQ} (e : MeasurableSet E)
    (h : ∀ q ∈ E, r ≤ geodesic p q) :
    mass (probability.restrict E) (oneLink s) p ≤ endpointCost T r := by
  have d : 0 < 36*s := by positivity
  have a : Integrable (oneLink s p) probability := int_compact (oneLink_left hs p)
  have b : Integrable (oneLink (36*s) p) probability := int_compact (oneLink_left d p)
  apply (setIntegral_mono_on a.integrableOn (b.const_mul (endpointCost T r)).integrableOn e
    (fun z hz => enlarged hs u v hr p z (h z hz))).trans
  rw [integral_const_mul]
  have c := (setIntegral_le_integral (s := E) b
    (ae_of_all _ fun z => (oneLink_pos d (by linarith) p z).le)).trans_eq (oneLink_mass d p)
  exact mul_le_of_le_one_right (endpointCost_pos T r).le c

end KSVacuum.Physical.PW.Micro
