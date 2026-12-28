import KSVacuum.AdiabaticSpeed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic

/-!
# Adiabatic transport without a bound on the full operator speed

For the exact forward and backward propagators U and W, differentiate
W(P + i Y/T)U. The commutator cancels the derivative of P, leaving
only a term controlled by Y′/T. A mean value bound handles the closed
interval and its endpoints.
-/

noncomputable section
open Set
namespace KSVacuum.Adiabatic

abbrev interval := Icc (0:ℝ) 1

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
  {c d : ℂ} {T : ℝ}

theorem moving_derivative (U W H G D : B) (c : ℂ) :
    (c • (W*H) * G + W * D)*U + W*G*((-c) • (H*U)) =
      W * (D + c • (H*G-G*H)) * U := by
  simp only [neg_smul,mul_neg,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
    smul_sub,sub_mul,mul_sub,mul_assoc]
  abel

theorem cancellation {A P R : B} (h : Reduced A P R) (V D : B)
    (e : ℝ) (hc : c*d = -1) :
    let H := A + e • (1:B)
    let G := P + d • Y P R V
    dProj P R V + d • D + c • (H*G-G*H) = d • D := by
  have k (Z : B) : (A+e • (1:B))*Z-Z*(A+e • (1:B)) = A*Z-Z*A := by
    rw [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,add_sub_add_right_eq_sub]
  dsimp only
  rw [k,mul_add,add_mul,h.ap,h.pa,zero_add,zero_add,mul_smul_comm,
    smul_mul_assoc,← smul_sub,h.commutator,smul_smul,hc,neg_one_smul]
  abel

structure Evolution (H U W : ℝ → B) (c : ℂ) : Prop where
  start : U 0 = 1
  back : W 0 = 1
  forward : ∀ t ∈ interval, HasDerivWithinAt U ((-c) • (H t*U t)) interval t
  backward : ∀ t ∈ interval, HasDerivWithinAt W (c • (W t*H t)) interval t
  un : ∀ t ∈ interval, ‖U t‖ ≤ 1
  wn : ∀ t ∈ interval, ‖W t‖ ≤ 1

variable {H U W P R V : ℝ → B} {t r l : ℝ}

def moving (U W P R V : ℝ → B) (d : ℂ) (t : ℝ) :=
  W t * (P t + d • Y (P t) (R t) (V t)) * U t

theorem moving_bound (u : Evolution H U W c) (hc : c*d = -1)
    (ht : t ∈ interval) {A : B} (h : Reduced A (P t) (R t)) {e : ℝ}
    (he : H t = A + e • (1:B))
    (hp : HasDerivWithinAt P (dProj (P t) (R t) (V t)) interval t)
    (hy : Speed (fun s => Y (P s) (R s) (V s)) interval t r l) :
    ∃ D, HasDerivWithinAt (moving U W P R V d) D interval t ∧ ‖D‖ ≤ ‖d‖ * l := by
  obtain ⟨D,hd,k⟩ := hy.slope
  have dg := hp.fun_add (hd.const_smul d)
  have m := ((u.backward t ht).fun_mul dg).fun_mul (u.forward t ht)
  simp only [Pi.smul_apply,moving_derivative,he,cancellation h _ _ e hc] at m
  refine ⟨_,m,?_⟩
  have p := (norm_smul_le d D).trans (mul_le_mul_of_nonneg_left k (norm_nonneg _))
  exact (prod_bound (prod_bound (u.wn t ht) p) (u.un t ht)).trans_eq (by ring)

theorem interval_bound {f : ℝ → B} {b : ℝ}
    (h : ∀ t ∈ interval, ∃ D, HasDerivWithinAt f D interval t ∧ ‖D‖ ≤ b) :
    ‖f 1 - f 0‖ ≤ b := by
  have e : DifferentiableOn ℝ f interval :=
    fun t ht => (h t ht).choose_spec.1.differentiableWithinAt
  have k : ∀ t ∈ interval, ‖derivWithin f interval t‖ ≤ b := by
    intro t ht
    obtain ⟨D,p,l⟩ := h t ht
    rw [p.derivWithin (uniqueDiffOn_Icc zero_lt_one _ ht)]
    exact l
  simpa using (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le e k
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)

end KSVacuum.Adiabatic
