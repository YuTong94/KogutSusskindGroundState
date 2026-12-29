import KSVacuum.EllipticCoverWalk

/-!
# Geometric resolvent weights of exact total mass
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

namespace Walk
variable {a c H : ℝ} {x y : ℤ} {U V : PlaneC}

def denom (k : ℕ) (a : ℝ) := a^2 + 4*k^2
def ratio (k : ℕ) (a : ℝ) := 4*k^2 / denom k a
def weight (k : ℕ) (a : ℝ) (n : ℕ) := (denom k a)⁻¹ * ratio k a ^ n

theorem denom_pos (k : ℕ) (ha : 0 < a) : 0 < denom k a := by unfold denom; positivity

theorem ratio_nonneg (k : ℕ) (a : ℝ) : 0 ≤ ratio k a := by unfold ratio denom; positivity

theorem ratio_lt (k : ℕ) (ha : 0 < a) : ratio k a < 1 := by
  rw [ratio,div_lt_one (denom_pos k ha)]
  unfold denom
  linarith [sq_pos_of_pos ha]

theorem weight_nonneg (k : ℕ) (a : ℝ) (n : ℕ) : 0 ≤ weight k a n := by
  unfold weight ratio denom
  positivity

theorem weight_sum (k : ℕ) (ha : 0 < a) :
    HasSum (weight k a) (1/a^2) := by
  have z := (hasSum_geometric_of_lt_one (ratio_nonneg k a) (ratio_lt k ha)).mul_left
    (denom k a)⁻¹
  have e : (denom k a)⁻¹ * (1 - ratio k a)⁻¹ = 1/a^2 := by
    rw [← mul_inv,ratio,mul_sub,mul_one,mul_div_cancel₀ _ (denom_pos k ha).ne',
      denom,add_sub_cancel_right,one_div]
  rwa [e] at z

def term (k : ℕ) (a : ℝ) (U : PlaneC) (x y : ℤ) (n : ℕ) :=
  (weight k a n : ℂ) * iter n U x y

def resolvent (k : ℕ) (a : ℝ) (U : PlaneC) (x y : ℤ) :=
  ∑' n, term k a U x y n

theorem majorant (h : Bounded U H) (k : ℕ) (a : ℝ) (x y : ℤ) (n : ℕ) :
    ‖term k a U x y n‖ ≤ weight k a n * H := by
  rw [term,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (bounded h n x y) (weight_nonneg ..)

theorem absolute (h : Bounded U H) (k : ℕ) (ha : 0 < a) (x y : ℤ) :
    Summable (fun n => ‖term k a U x y n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (majorant h k a x y)
    ((weight_sum k ha).summable.mul_right H)

theorem result_bound (h : Bounded U H) (k : ℕ) (ha : 0 < a) :
    Bounded (resolvent k a U) (1/a^2 * H) := by
  intro x y
  have b := absolute h k ha x y
  exact (norm_tsum_le_tsum_norm b).trans
    ((b.tsum_le_tsum (majorant h k a x y) ((weight_sum k ha).summable.mul_right H)).trans_eq
      ((weight_sum k ha).mul_right H).tsum_eq)

theorem result_limit {F : ℕ → PlaneC} (hb : ∀ d, Bounded (F d) H)
    (h : ∀ x y, Tendsto (fun d => F d x y) atTop (𝓝 (U x y)))
    (k : ℕ) (ha : 0 < a) (x y : ℤ) :
    Tendsto (fun d => resolvent k a (F d) x y) atTop (𝓝 (resolvent k a U x y)) :=
  tendsto_tsum_of_dominated_convergence (f := fun d n => term k a (F d) x y n)
    ((weight_sum k ha).summable.mul_right H)
    (fun n => tendsto_const_nhds.mul (limit h n x y))
    (Eventually.of_forall fun d => majorant (hb d) k a x y)

end Walk

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
