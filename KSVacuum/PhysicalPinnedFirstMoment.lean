import KSVacuum.PhysicalPinnedSpin
import KSVacuum.ClosedEnergy

/-!
# The first spin energy moment on the physical form domain
-/

noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.FixedBox.Casimir

open UniformGap (Domain Space)
open Poly Tensor
open PW.Micro.Evolution (coeff)
set_option maxRecDepth 8000

variable {N : ℕ} [NeZero N]

/-- The finite derivative test is the spin energy on the projected vector.
The input need not already have strong derivatives. -/
theorem probe_spin (v : Space N) (n : ℕ) :
    Poly.probe (NeZero.pos N) n v.val =
      ∑ i : Multi N n, PW.energy i * ‖coeff i v.val‖^2 := by
  have e : Poly.probe (NeZero.pos N) n v.val =
      casimir (embed (NeZero.pos N) .physical n (part n v)) := by
    unfold Poly.probe casimir
    refine sum_congr rfl fun i _ => ?_
    change ‖projectedD (NeZero.pos N) i n v.val‖^2 =
      ‖deriv (orbit (NeZero.pos N) i (proj N n v.val)) 0‖^2
    rw [(deriv_projected (NeZero.pos N) i n v.val).deriv]
  rw [e]
  apply Complex.ofReal_injective
  rw [← kinetic_form,← (liftBand (NeZero.pos N) n).inner_map_map,
    ← (fullBasis (NeZero.pos N) n).sum_inner_mul_inner,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [fullBasis_apply,← inner_conj_symm,mode_part,mode_kinetic,mul_left_comm,
    Complex.conj_mul',Complex.ofReal_mul,Complex.ofReal_pow]

/-- Uniform boundedness of the first moments over all finite spin cutoffs
is equivalent to membership in the gauge-invariant form domain. -/
theorem form_domain (v : Space N) :
    v.val ∈ domain (NeZero.pos N) .physical ↔
      ∃ C : ℝ, ∀ n, (∑ i : Multi N n, PW.energy i * ‖coeff i v.val‖^2) ≤ C := by
  constructor
  · intro h
    let w : Domain N := ⟨v.val,h⟩
    refine ⟨casimir w,fun n => ?_⟩
    rw [← probe_spin v n]
    exact probe_le n w
  · rintro ⟨C,h⟩
    have e (n : ℕ) : Poly.probe (NeZero.pos N) n v.val ≤ C :=
      (probe_spin v n).le.trans (h n)
    exact ⟨probe_domain e,v.property⟩

end KSVacuum.Physical.FixedBox.Casimir
