import KSVacuum.EllipticLocal

/-!
# Euler's product at imaginary argument and the first slab multiplier
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open Filter
open scoped Topology
variable {x a c t p : ℝ}

def damp (x : ℝ) := if x = 0 then 1 else x / sinh x

def normalized (a p : ℝ) := a^2 / (a^2+p^2)

def mix (t a p : ℝ) := t^2 + (1-t^2)*normalized a p

def product (s : ℕ → ℝ) (t : ℝ) (n : ℕ) (p : ℝ) :=
  ∏ i ∈ range n, mix t (s i) p

theorem damp_pos (h : 0 ≤ x) : 0 < damp x := by
  rcases h.eq_or_lt with rfl|h
  · simp [damp]
  rw [damp,ite_eq_right h.ne']
  exact div_pos h (sinh_pos_iff.mpr h)

theorem normalized_pos (h : 0 < a) (p : ℝ) : 0 < normalized a p := by
  unfold normalized
  positivity

theorem normalized_le (h : 0 < a) (p : ℝ) : normalized a p ≤ 1 :=
  (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))

theorem mix_zero (a p : ℝ) : mix 0 a p = normalized a p := by simp [mix]

theorem double_argument (x : ℝ) :
    (π:ℂ) * Slab.imaginary x = (x:ℂ)*Complex.I := by
  have hp := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  unfold Slab.imaginary
  field_simp

theorem imaginary_ratio (x : ℝ) :
    Complex.sin ((π:ℂ)*Slab.imaginary x)/((π:ℂ)*Slab.imaginary x) =
    ((sinh x / x:ℝ):ℂ) := by
  rw [double_argument,Complex.sin_mul_I,Complex.ofReal_div,Complex.ofReal_sinh,
    mul_div_mul_right _ _ Complex.I_ne_zero]

theorem euler_factor (hc : 0 < c) (p : ℝ) (n : ℕ) :
    1 + sineTerm (Slab.imaginary (c*p)) n = ((normalized (mass c n) p)⁻¹:ℝ) := by
  have q : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have s : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have u : (n:ℂ)+1 ≠ 0 := Nat.cast_add_one_ne_zero n
  rw [sineTerm,Slab.imaginary,mul_pow,Complex.I_sq,normalized,inv_div,mass]
  push_cast
  field_simp

theorem damp_limit (hc : 0 < c) (hp : 0 ≤ p) :
    Tendsto (fun n => product (mass c) 0 n p) atTop (𝓝 (damp (c*p))) := by
  rcases hp.eq_or_lt with rfl|hp
  · have v (n : ℕ) : normalized (mass c n) 0 = 1 := by
      simp [normalized,(mass_pos hc n).ne']
    simp [product,mix_zero,v,damp]
  have h := mul_pos hc hp
  have d : Slab.imaginary (c*p) ≠ 0 := by
    unfold Slab.imaginary
    exact mul_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr h.ne')
      (Complex.ofReal_ne_zero.mpr pi_pos.ne')) Complex.I_ne_zero
  have u := tendsto_euler_sin_prod' d
  simp only [euler_factor hc,← Complex.ofReal_prod,imaginary_ratio (c*p)] at u
  have v := (Complex.continuous_re.tendsto _).comp u
  simp only [Function.comp_def,Complex.ofReal_re,prod_inv_distrib] at v
  have z := v.inv₀ (div_pos (sinh_pos_iff.mpr h) h).ne'
  simpa only [inv_inv,inv_div,product,mix_zero,damp,ite_eq_right h.ne'] using z

end KSVacuum.Uneven.Slab.Elliptic
