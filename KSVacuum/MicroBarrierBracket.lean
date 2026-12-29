import KSVacuum.MicroBarrierRadial
import KSVacuum.MicroBarrierWindowJet
import KSVacuum.MicroBarrierDrift

/-!
# The one-link comparison inequality, uniformly in the number of links
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

private theorem bracket {a c g L Q F K : ℝ} (ha : 0 < a) (hc : 0 < c) (v : a ≤ c)
    (h : 0 ≤ g) (l : L ≤ 1) (q : Q ≤ g/2) (w : F ≤ K*c-g/c) :
    a/2 * L + a * steepness a c/2 * Q + F ≤ (1+K)*c - g/(2*c) := by
  have b : a/2 * L ≤ c := by
    linarith only [mul_le_of_le_one_right (by positivity : 0 ≤ a/2) l,v,hc]
  have p : a * steepness a c/2 * Q ≤ g/(2*c) := by
    refine (mul_le_mul_of_nonneg_left q
      (by have := steepness_pos ha hc; positivity : 0 ≤ a*steepness a c/2)).trans ?_
    unfold steepness
    field_simp
    linarith only [h]
  have z : g/c = 2*(g/(2*c)) := by ring
  linarith only [p,b,w,z]

variable {I : Type} [Fintype I] {a c s R K H C : ℝ} {Y A : LinkField I}
  {L E : Profile I} {b : ℕ → Profile I}

def factor (A : LinkField I) (a c R : ℝ) (e : I) (Y : LinkField I) :=
  window a c (radial R) (height A e Y)

theorem factor_smooth (a c R : ℝ) (e : I) (s : ℝ) (A Y : LinkField I) :
    SmoothAt (fun _ => factor A a c R e) s Y :=
  (height_smooth A e s Y).window a c (radial R)

theorem factor_bound (ha : 0 < a) (hc : 0 < c) (v : a ≤ c) (u : R ≤ π) (hK : 0 ≤ K)
    (scale : (1+K)*c^2 ≤ radial R/4) (small : leakage a c (radial R) ≤ 1/2)
    (e : I) (z : geodesic (A e) (Y e) < R)
    (w : a * pairAt e (L s) (height A e) Y ≤ K*c - height A e Y/c) :
    -penalty a c (radial R) K * factor A a c R e Y ≤ drift e a (L s) (factor A a c R e) Y := by
  have d := (height_smooth A e s Y).toRegularAt.window_drift a c (radial R) e (L s)
  refine le_trans ?_ d.ge
  have t := height_nonneg A e Y
  apply window_error ha hc hK t (height_lt A e Y u z) scale small
  exact bracket ha hc v t (by rw [height_lap]; linarith) (height_pair_le A e Y) w

def driftPrice (H C : ℝ) := 3*(H+4*C)

theorem log_inward (ha : 0 < a) (hc : 0 < c) (hs : 0 < s)
    (va : a ≤ c) (vs : s ≤ c) (u : c ≤ 1) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (h : RegularAt E s Y) (k : ∀ j ≤ 3, RegularAt (b j) s Y)
    (d : Coefficients b C s Y) (r : Remainder A E H s Y)
    (e : I) (z : geodesic (A e) (Y e) ≤ π) :
    a * pairAt e (wkbLog a E b s) (height A e) Y ≤ driftPrice H C*c - height A e Y/c := by
  have p := drift_coordinate ha hs (va.trans u) (vs.trans u) hC h k d r e
  refine (drift_test va vs hC hH e (height A e) (height_diff_le A e Y) p).trans ?_
  exact sub_le_sub_left ((div_le_div_of_nonneg_right (sigma_pair A e Y z) hc.le).trans
    (div_le_div_of_nonneg_left ((height_nonneg A e Y).trans (sigma_pair A e Y z)) hs vs)) _

end Barrier

end KSVacuum.Physical.PW.Micro
