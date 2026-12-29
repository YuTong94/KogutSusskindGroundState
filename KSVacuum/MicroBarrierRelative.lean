import KSVacuum.MicroBarrierTransport
import KSVacuum.MicroHeatFlat

/-!
# A nonsingular relative density for the WKB point mass
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
variable {I : Type} [Fintype I]

def sigma (A Y : LinkField I) := 1/2 * ∑ e, geodesic (A e) (Y e)^2

def excess (a : ℝ) (A : LinkField I) (E : Profile I) (b : ℕ → Profile I) : Profile I :=
  fun s Y => -(E s Y - sigma A Y/s)/a + ∑ j ∈ range 4, a^j*b j s Y

def relative (a : ℝ) (A : LinkField I) (E : Profile I) (b : ℕ → Profile I) : Profile I :=
  fun s Y => exp (excess a A E b s Y) * ∏ i, flatRatio (a*s) (A i) (Y i)

variable {a s : ℝ} (ha : 0 < a) (A Y : LinkField I) (E : Profile I) (b : ℕ → Profile I)

theorem flat_product (a s : ℝ) :
    (∏ i, flatRadial (a*s) (geodesic (A i) (Y i)/2)) =
      (2*heatScale (a*s))^Fintype.card I * exp (-(sigma A Y/s)/a) := by
  unfold flatRadial
  rw [prod_mul_distrib,prod_const,card_univ,← exp_sum]
  refine congrArg (fun x => (2*heatScale (a*s))^Fintype.card I * exp x) ?_
  rw [sigma,mul_sum]
  simp only [sum_div,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

include ha

theorem relative_identity (hs : 0 < s) (u : a*s ≤ 1) :
    freeDensity (a*s) A Y * relative a A E b s Y = wkb a E b s Y := by
  have d : 0 < freeDensity (a*s) A Y := free_pos (mul_pos ha hs) u A Y
  simp only [relative,flatRatio,prod_div_distrib]
  rw [flat_product,wkb_formula ha hs]
  change freeDensity (a*s) A Y * (exp _ * (_ / freeDensity (a*s) A Y)) = _
  have m (x y z : ℝ) (h : 0 < z) : z*(x*(y/z)) = x*y := by field_simp
  rw [m _ _ _ d,mul_left_comm,← exp_add]
  unfold excess
  ring_nf

theorem relative_tendsto
    (w : Tendsto (Function.uncurry (excess a A E b)) (𝓝[>] 0 ×ˢ 𝓝 A) (𝓝 0)) :
    Tendsto (Function.uncurry (relative a A E b)) (𝓝[>] 0 ×ˢ 𝓝 A) (𝓝 1) := by
  have d (e : I) : Tendsto
      (fun x : ℝ × LinkField I => flatRatio (a*x.1) (A e) (x.2 e))
      (𝓝[>] 0 ×ˢ 𝓝 A) (𝓝 1) :=
    flatRatio_tendsto ((positive_scale ha).comp tendsto_fst)
      (((continuous_apply e).tendsto A).comp tendsto_snd)
  have h := w.rexp.mul (tendsto_finsetProd univ fun e _ => d e)
  simpa only [exp_zero,prod_const_one,mul_one,relative,Function.uncurry] using! h

end Barrier

end KSVacuum.Physical.PW.Micro
