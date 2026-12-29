import KSVacuum.MicroLocalDomain

/-!
# The one-link offset and the two-direction propagation step in physical units
-/

noncomputable section
open Filter Topology Metric Finset MeasureTheory
open scoped Quaternion RealInnerProductSpace unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler
open PW.Micro Haar
variable {N M : ℕ} [NeZero N] [NeZero M]

namespace Locality
open Real

variable {q : ℝ}

theorem short_decay (p : Level q) (n : ℕ) :
    q^((n-3)/2) ≤ (q^2)⁻¹ * exp (-((-log q/2)*(n:ℝ))) := by
  have v := p.pos
  rw [← div_eq_inv_mul,le_div_iff₀ (sq_pos_of_pos v),← pow_add,
    ← exp_log (pow_pos v _),log_pow,exp_le_exp]
  have t : (n:ℝ) ≤ 2*((((n-3)/2+2:ℕ):ℝ)) := by
    exact_mod_cast (show n ≤ 2*((n-3)/2+2) by omega)
  have h := mul_le_mul_of_nonpos_right t (log_nonpos v.le p.top.le)
  linarith only [h]

theorem short_rate (p : Level q) : 0 < -log q/2 :=
  div_pos (neg_pos.mpr (log_neg p.pos p.top)) zero_lt_two

end Locality

end KSVacuum.Physical.MicroEuler
