import KSVacuum.PWFiniteGap

/-!
# A common finite-count constant on a closed positive coupling range
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Real
variable {N m K : ℕ} {x₀ x u : ℝ}

def heightCap (K : ℕ) (x₀ : ℝ) := (8*(K:ℝ)^4+16)/x₀^2

def lowerCap (K : ℕ) (x₀ : ℝ) := exp (-20*heightCap K x₀) * (1/2:ℝ)^(2*K^2)

def rhoCap (K : ℕ) (x₀ : ℝ) := (lowerCap K x₀ / upper K)^2

theorem lowerCap_pos (K : ℕ) (x₀ : ℝ) : 0 < lowerCap K x₀ := by unfold lowerCap; positivity
theorem rhoCap_pos (K : ℕ) (x₀ : ℝ) : 0 < rhoCap K x₀ :=
  pow_pos (div_pos (lowerCap_pos _ _) (upper_pos _)) _

theorem height_le (p : Problem N m) (hk : N ≤ K) (hx : 0 < x₀) (hx' : x₀ ≤ p.x)
    (hu : p.u ≤ 1) : p.height ≤ heightCap K x₀ := by
  have b : (N:ℝ) ≤ K := by exact_mod_cast hk
  unfold Problem.height heightCap
  refine div_le_div₀ (by positivity) ?_ (by positivity) (by gcongr)
  exact add_le_add (by gcongr) (by linarith)

theorem rhoCap_le (p : Problem N m) (hk : N ≤ K) (hx : 0 < x₀) (hx' : x₀ ≤ p.x)
    (hu : p.u ≤ 1) : rhoCap K x₀ ≤ rho p := by
  have a : 2*N^2 ≤ 2*K^2 := by gcongr
  have b : lowerCap K x₀ ≤ lower p := by
    unfold lower lowerCap
    refine mul_le_mul (exp_le_exp.mpr ?_)
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) a)
      (by positivity) (by positivity)
    linarith only [height_le p hk hx hx' hu]
  exact pow_le_pow_left₀ (div_pos (lowerCap_pos _ _) (upper_pos _)).le
    (div_le_div₀ (lower_pos p).le b (upper_pos _) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) a)) _

theorem finite_uniform (hn : 0 < N) (hN : 2 ≤ N) (hm : 1 < m) (hk : N ≤ K)
    (hx : 0 < x₀) (hx' : x₀ ≤ x) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    x₀ * (rhoCap K x₀ / 20) ≤ gap hn hm x u := by
  let p := fullProblem hN hm (hx.trans_le hx') hu
  refine le_trans ?_ (finite_gap hN hm (hx.trans_le hx') hu hn)
  exact mul_le_mul hx' (div_le_div_of_nonneg_right (rhoCap_le p hk hx hx' hu') (by norm_num))
    (div_nonneg (rhoCap_pos _ _).le (by norm_num)) (hx.le.trans hx')

end KSVacuum.Physical.PW
