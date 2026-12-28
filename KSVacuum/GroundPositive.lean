import KSVacuum.ClippingEnergy
import KSVacuum.ZeroSet
import KSVacuum.ElectricKernel

/-!
# Every nonzero nonnegative minimizer is positive almost everywhere

No heat equation regularity is used. The projected Poincaré inequality
passes to the zero set by continuity of the multiplier interaction.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace KSVacuum.Physical
open Haar Poly

variable {N m : ℕ} {hn : 0 < N} {j : Sector}

theorem one_value (N : ℕ) : ∀ᵐ U ∂law N, one N U = 1 := wave_value (1 : Functions N)

theorem ae_zero {v : States hn j} (h : ∀ᵐ U ∂law N, v.val U = 0) : v = 0 :=
  Subtype.ext (Lp.eq_zero_iff_ae_eq_zero.mpr h)

theorem constant_ae (c : ℂ) : ∀ᵐ U ∂law N, (c • one N) U = c := by
  filter_upwards [Lp.coeFn_smul c (one N),one_value N] with U h a
  rw [h,Pi.smul_apply,smul_eq_mul,a,mul_one]

namespace Problem
variable (p : Problem N m) {v : p.State}

def compatible : Set (Hilbert N) :=
  {w | p.x/2 * (3/4 * ‖w - proj N 0 w‖^2) ≤ p.interaction w}

theorem compatible_closed : IsClosed p.compatible :=
  isClosed_le (continuous_const.mul (continuous_const.mul
    ((continuous_id.sub (proj N 0).continuous).norm.pow 2))) p.interaction_continuous

theorem compatible_clip (hv : v ∈ p.bottom) (h : Nonnegative v) (n : ℕ) :
    (zeroTest v n).val ∈ p.compatible :=
  (mul_le_mul_of_nonneg_left (variation_zero (zeroTest v n)) (half_pos p.hx).le).trans
    (p.clip_bound (p.bottom.smul_mem (n:ℂ) hv) (h.scale n))

theorem compatible_constant {w : Hilbert N} (h : w ∈ p.compatible)
    (e : ∀ᵐ U ∂law N, w U = 0 ∨ w U = 1) : ∃ c : ℂ, c • one N = w := by
  have k := p.indicator_interaction e
  change p.x/2 * (3/4 * ‖w - proj N 0 w‖^2) ≤ _ at h
  rw [k] at h
  have a : w = proj N 0 w := by
    by_contra! he
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    have hx := p.hx
    exact (not_lt_of_ge h (by positivity))
  apply zero_coefficient
  rw [a]
  exact proj_member _ _

theorem positive (hv : v ∈ p.bottom) (h : Nonnegative v) (ne : v ≠ 0) :
    ∀ᵐ U ∂law N, v.val U ≠ 0 := by
  obtain ⟨w,hw,k⟩ := h.zeroTest_limit
  have c := p.compatible_closed.mem_of_tendsto k (Eventually.of_forall (p.compatible_clip hv h))
  obtain ⟨a,rfl⟩ := p.compatible_constant c (hw.mono fun U h => by rw [h]; split <;> simp)
  have e : a = 0 := by
    by_contra ha
    apply ne
    apply ae_zero
    filter_upwards [hw,constant_ae a] with U z l
    by_contra hz
    rw [l,ite_eq_right hz] at z
    exact ha z
  filter_upwards [hw,constant_ae a] with U z l
  intro hU
  rw [l,e,ite_eq_left hU] at z
  exact zero_ne_one z

theorem unique_continuation (hv : v ∈ p.bottom) (ne : v ≠ 0) :
    ∀ᵐ U ∂law N, v.val U ≠ 0 := by
  have hw : modulus.act v ≠ 0 := by
    intro e
    apply ne
    apply ae_zero
    have h := modulus.act_value v
    rw [e,Submodule.coe_zero] at h
    filter_upwards [h,Lp.coeFn_zero ℂ 2 (law N)] with U a b
    rw [b,Pi.zero_apply] at a
    simpa [modulus] using a.symm
  filter_upwards [p.positive (p.abs_mem hv) (abs_positive v) hw,
    modulus.act_value v] with U e k
  rw [k] at e
  simpa [modulus] using e

end Problem
end KSVacuum.Physical
