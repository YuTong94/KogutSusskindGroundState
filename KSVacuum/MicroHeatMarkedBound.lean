import KSVacuum.MicroHeatSplit

/-!
# Uniform exponential moments of a one-link excursion with endpoints fixed
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Quadrature.Hopf TimeRing

def excursion (a θ : ℝ) (p x : GroupQ) := exp (8*θ/a * geodesic p x ^2)

theorem excursion_continuous (a θ : ℝ) (p : GroupQ) : Continuous (excursion a θ p) :=
  (continuous_const.mul ((continuous_first geodesic_continuous p).pow 2)).rexp

theorem heatScale_anti {s t : ℝ} (hs : 0 < s) (e : s ≤ t) :
    heatScale t ≤ heatScale s :=
  div_le_div_of_nonneg_left (sqrt_nonneg _) (by positivity : 0 < s*√s)
    (mul_le_mul e (sqrt_le_sqrt e) (sqrt_nonneg _) (hs.le.trans e))

variable {a c θ : ℝ} (ha : 0 < a) (hc : 0 < c)
  (small : 36 * (a*c) ≤ 1) (k : 64*θ*c ≤ 1)
include ha hc small k

theorem enlarged_excursion {t : ℝ} (ht : 0 < t) (v : t ≤ a*c) (p x : GroupQ) :
    oneLink t p x * excursion a θ p x ≤ 216 * upperRatio * oneLink (36*t) p x := by
  have w : 8*θ/a ≤ (1/8)/(a*c) := by
    rw [div_le_div_iff₀ ha (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left k ha.le]
  have r := mul_le_mul_of_nonneg_right w (sq_nonneg (geodesic p x))
  have h : exp (-(1/8)*geodesic p x^2/(a*c)) * excursion a θ p x ≤ 1 := by
    rw [excursion,← exp_add,exp_le_one_iff]
    rw [show -(1/8)*geodesic p x^2/(a*c) = -((1/8)/(a*c)*geodesic p x^2) by ring]
    linarith only [r]
  have y := enlarged ht v small (geodesic_bounds p x).1 p x le_rfl
  have d := (oneLink_pos (by positivity : 0 < 36*t) (by linarith only [small,v]) p x).le
  have a' := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 216) upperRatio_pos.le) d
  apply (mul_le_mul_of_nonneg_right y (show 0 ≤ excursion a θ p x from (exp_pos _).le)).trans
  unfold endpointCost
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right a' h)
  ring

theorem excursion_integral (n : ℕ) (j : Fin (n+n+1)) (p q : GroupQ) :
    (∫ z, chainDensity (bridgeStep (a*c) n) p q z * excursion a θ p (z j)
      ∂base probability (n+n+1)) ≤ 216*upperRatio^2*heatScale (a*c) := by
  have h := excursion_continuous a θ p
  have w := mul_pos ha hc
  obtain ⟨t,u,ht,hu,e,b⟩ := interior_law w (by linarith only [small]) h n j p q
  rw [b]
  have r : t ≤ a*c := by linarith only [hu,e]
  have v : 0 < 36*t := by positivity
  have y : 36*t+u ≤ 1 := by linarith only [small,e,r]
  have z : a*c ≤ 36*t+u := by linarith only [e,ht]
  have d : Integrable (fun x => oneLink t p x * (excursion a θ p x * oneLink u x q))
      probability := int_compact ((oneLink_left ht p).mul (h.mul (oneLink_right hu q)))
  have f : Integrable (fun x => oneLink (36*t) p x * oneLink u x q)
      probability := int_compact ((oneLink_left v p).mul (oneLink_right hu q))
  refine (integral_mono d (f.const_mul (216*upperRatio)) ?_).trans ?_
  · intro x
    simp only [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (enlarged_excursion ha hc small k ht r p x)
      (oneLink_pos hu (by linarith only [y,v]) x q).le
  rw [integral_const_mul,oneLink_add v hu]
  have g := (oneLink_max (add_pos v hu) y p q).trans
    (mul_le_mul_of_nonneg_left (heatScale_anti w z) upperRatio_pos.le)
  exact (mul_le_mul_of_nonneg_left g
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 216) upperRatio_pos.le)).trans_eq (by ring)

end KSVacuum.Physical.PW.Micro
