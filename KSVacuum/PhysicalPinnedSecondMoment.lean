import KSVacuum.PhysicalPinnedSpin
import KSVacuum.PhysicalPinnedNested

/-!
# Second electric moment of a physical finite-spin section
-/

noncomputable section
open scoped InnerProductSpace
namespace KSVacuum.Physical.FixedBox.Casimir

open UniformGap (Space)
open Poly Tensor
open PW.Micro.Evolution (coeff)
variable {N : ℕ} [NeZero N]

/-- Parseval in the full tensor basis counts each product mode once,
including when the input belongs to the invariant sector. -/
theorem kinetic_moment (v : Space N) (n : ℕ) :
    ‖kineticSection v n‖^2 = ∑ i : Multi N n, (PW.energy i)^2 * ‖coeff i v.val‖^2 := by
  change ‖liftBand (NeZero.pos N) n
    (kinetic (embed (NeZero.pos N) .physical n) (part n v))‖^2 = _
  rw [← (fullBasis (NeZero.pos N) n).sum_sq_norm_inner_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fullBasis_apply,mode_kinetic,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end KSVacuum.Physical.FixedBox.Casimir
