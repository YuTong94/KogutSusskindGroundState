import KSVacuum.PWPositiveMode

/-!
# Removing the rank-one part of the interacting heat operator
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Real Transfer
variable {N m : ℕ} (p : Problem N m)

theorem lower_pos : 0 < lower p := by unfold lower; positivity
theorem upper_pos (N : ℕ) : 0 < upper N := by unfold upper; positivity

def rho := (lower p / upper N)^2

theorem rho_pos : 0 < rho p := pow_pos (div_pos (lower_pos p) (upper_pos N)) 2

theorem mass_nonneg {f : RealSpace N} (hf : 0 ≤ f) : 0 ≤ haarMass f :=
  integral_nonneg_of_ae ((Lp.coeFn_nonneg f).mpr hf)

theorem scalar_minorant {a b l F G w f g : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hl : 0 < l) (hf : 0 ≤ f) (hg : 0 ≤ g) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hx : l*F ≤ b*w*f) (hy : l*G ≤ b*w*g) (hz : a*w*w ≤ l) :
    (a/b)^2 * l * F * G ≤ a*f*g := by
  apply le_of_mul_le_mul_left _ hl
  calc
    _ = (a/b)^2 * ((l*F)*(l*G)) := by ring
    _ ≤ (a/b)^2 * ((b*w*f)*(b*w*g)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hx hy (mul_nonneg hl.le hG)
        ((mul_nonneg hl.le hF).trans hx)) (sq_nonneg _)
    _ = a*f*g * (a*w*w) := by field_simp
    _ ≤ a*f*g * l := mul_le_mul_of_nonneg_left hz (by positivity)
    _ = _ := mul_comm _ _

variable {w f g : RealSpace N}

theorem minorant (hp : p.j = .full) (hw : 0 ≤ w) (hn : ‖w‖ = 1)
    (he : (twenty p).op w = decay p 0 • w) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    rho p * decay p 0 * ⟪w,f⟫_ℝ * ⟪w,g⟫_ℝ ≤ ⟪(twenty p).op f,g⟫_ℝ := by
  have x := (interacting_bounds p hp hw hf).2
  have y := (interacting_bounds p hp hw hg).2
  have z := (interacting_bounds p hp hw hw).1
  rw [he,real_inner_smul_left] at x y z
  rw [real_inner_self_eq_norm_sq,hn,one_pow,mul_one] at z
  exact (scalar_minorant (lower_pos p).le (upper_pos N) (decay_pos p 0)
    (mass_nonneg hf) (mass_nonneg hg) (inner_nonnegative hw hf) (inner_nonnegative hw hg)
    x y z).trans (interacting_bounds p hp hf hg).1

end KSVacuum.Physical.PW
