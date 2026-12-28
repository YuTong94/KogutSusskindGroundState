import KSVacuum.PhysicalSpectrum
import KSVacuum.FormContraction

/-!
# The ground space is stable under conjugation and modulus

The quadratic minimum and weak eigenvalue characterizations agree
also for unnormalized vectors.
-/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar

def modulus : Contraction where
  f z := (‖z‖:ℂ)
  zero := by simp
  lip := LipschitzWith.of_dist_le_mul fun z w => by
    rw [NNReal.coe_one,one_mul,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,dist_eq_norm]
    rw [← dist_eq_norm]
    exact dist_norm_norm_le z w

def reflect : Contraction where
  f z := conj z
  zero := map_zero _
  lip := LipschitzWith.of_dist_le_mul fun z w => by
    simp [dist_eq_norm,← map_sub]

namespace Problem
variable {N m : ℕ} (p : Problem N m) {v : p.State}

def bottom : Submodule ℂ p.State where
  carrier := {v | ∀ w, pair p.hm p.x p.u w v = (p.level 0:ℂ) * ⟪w,v⟫_ℂ}
  zero_mem' w := by simp [pair,electric_zero]
  add_mem' {v z} hv hz w := by rw [pair_add,hv,hz,inner_add_right,mul_add]
  smul_mem' c z hz w := by
    rw [pair_smul,hz,inner_smul_right (𝕜 := ℂ) w z,mul_left_comm]

theorem bottom_iff : v ∈ p.bottom ↔ p.Q v = p.level 0 * ‖v‖^2 := by
  constructor
  · intro h
    have k := h v
    rw [pair_diag,inner_self_eq_norm_sq_to_K] at k
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,Complex.ofReal_pow]
    exact k
  · intro h
    have k (z : p.State) : 0 ≤ (shifted p.hm p.x p.u (p.level 0) z z).re := by
      rw [shifted_diag,Complex.ofReal_re]
      exact sub_nonneg.mpr (p.lower (by intro i hi; omega))
    have r (w : p.State) : (shifted p.hm p.x p.u (p.level 0) w v).re = 0 := by
      apply linear_zero (k w)
      intro t
      have z := k (v + (t:ℂ) • w)
      change form p.pos p.hm p.j p.x p.u v = _ at h
      rwa [shifted_line,shifted_diag _ _ _ _ v,Complex.ofReal_re,h,sub_self,zero_add] at z
    intro w
    apply sub_eq_zero.mp
    change shifted p.hm p.x p.u (p.level 0) w v = 0
    have z : shifted p.hm p.x p.u (p.level 0) (Complex.I • w) v =
        -Complex.I * shifted p.hm p.x p.u (p.level 0) w v := by
      rw [shifted,pair_scale,inner_smul_left (𝕜 := ℂ) w v,Complex.conj_I,shifted]
      ring
    have l := r (Complex.I • w)
    rw [z,neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg] at l
    exact Complex.ext (r w) l

theorem ground_mem : p.vector 0 ∈ p.bottom := p.eigen 0

theorem bottom_act (h : v ∈ p.bottom) (c : Contraction) (f : ∀ z, ‖c.f z‖ = ‖z‖) :
    c.act v ∈ p.bottom := by
  have e : ∀ᵐ U ∂law N, ‖(c.act v).val U‖ = ‖v.val U‖ := by
    filter_upwards [c.act_value v] with U he
    rw [he,f]
  have hn : ‖c.act v‖^2 = ‖v‖^2 := by
    change ‖(c.act v).val‖^2 = ‖v.val‖^2
    rw [← amplitude_mass,← amplitude_mass]
    exact integral_congr_ae (e.mono fun _ he => congrArg (·^2) he)
  have k (g : Config N → ℝ) : expectation g (c.act v).val = expectation g v.val := by
    apply integral_congr_ae
    filter_upwards [e] with U he
    rw [he]
  apply p.bottom_iff.mpr
  refine le_antisymm ?_ (p.lower (by intro i hi; omega))
  rw [hn,← p.bottom_iff.mp h]
  unfold Q form
  rw [k (mag p.pos),k (pin p.pos p.hm)]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (c.bound v) (half_pos p.hx).le) _

theorem abs_mem (h : v ∈ p.bottom) : modulus.act v ∈ p.bottom :=
  p.bottom_act h _ fun z => by simp [modulus]

theorem reflect_mem (h : v ∈ p.bottom) : reflect.act v ∈ p.bottom :=
  p.bottom_act h _ fun z => by simp [reflect]

end Problem
end KSVacuum.Physical
