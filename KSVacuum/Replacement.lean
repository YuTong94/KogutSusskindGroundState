import KSVacuum.WordAction
import KSVacuum.ClosureAverage

/-!
# Uniform cubic cost in the sampled action

The comparison uses the exact pin on an entire ring. The quadratic
form is the one from the remaining plan, and its coefficient includes
the original insertion mesh. The exponent left after division by x is
3(49/100) − 1 = 47/100.
-/

noncomputable section
open Real Finset
namespace KSVacuum.Weak
open Hodge
variable {ι : Type*} [Fintype ι] {L M : ℕ} {x α δ d T b : ℝ}

def sampledPin (r : Plan L M) (α δ x : ℝ) (U : ι → Links) :=
  α*δ/x * ∑ j, r.pin Smoothing.profile (expLinks (U j) 1)

def linearPin (r : Plan L M) (α δ x : ℝ) (U : ι → Links) :=
  α*δ/(2*x) * ∑ j, pinMass r (U j)

theorem pin_term (r : Plan L M) (hr : r.Large) (hl : 0 < L) (hx : 0 < x)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hδ : 0 < δ) (ht : Fintype.card ι * δ ≤ T)
    (U : ι → Links) (hu : ∀ j, Angular (U j)) (hd : 0 ≤ d)
    (he : ∀ j v i, ‖U j v i‖ ≤ d) :
    |sampledPin r α δ x U - linearPin r α δ x U| ≤ 2*T*(L:ℝ)^6*d^3/x := by
  have h : (15:ℝ)^r.depth ≤ L :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (15:ℝ) ≤ 20) r.depth).trans (hr.twenty hl)
  let P (j : ι) := r.pin Smoothing.profile (expLinks (U j) 1)
  have e (j : ι) : |P j - 1/2 * pinMass r (U j)| ≤ 2 * (L:ℝ)^6 * d^3 := by
    apply (r.pin_cubic Smoothing.profile (hu j) (he j)).trans
    calc
      _ ≤ 12 * ((L:ℝ) * L * (d/2))^3 := by gcongr
      _ ≤ _ := by nlinarith [show 0 ≤ (L:ℝ)^6 * d^3 by positivity]
  rw [sampledPin,linearPin,show α*δ/(2*x) = α*δ/x*(1/2) by ring,
    mul_assoc (α*δ/x),← mul_sub,mul_sum,← sum_sub_distrib,abs_mul,
    abs_of_nonneg (show 0 ≤ α*δ/x by positivity)]
  have h₁ := (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul univ _ _ (fun j _ => e j))
  rw [card_univ,nsmul_eq_mul] at h₁
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
  calc
    _ = 2 * (α*(Fintype.card ι*δ)) * L^6 * d^3 / x := by ring
    _ ≤ _ := by
      have h₂ := (mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ Fintype.card ι*δ) ha').trans ht
      gcongr

def leftover : ℝ := 47/100

theorem cubic_exponent (hx : 0 < x) : (x^η)^3 / x = x^leftover := by
  rw [← rpow_mul_natCast hx.le,← rpow_sub_one hx.ne']
  norm_num [η,leftover]

def widthAt (C : ℝ) (k : ℕ) (x : ℝ) := C * R x ^ k * x ^ η

def pinCost (m : ℕ) (C T : ℝ) (k : ℕ) (x : ℝ) :=
  (2*T*(m:ℝ)^6*C^3) * R x^(12+3*k) * x^leftover

def wordError (m : ℕ) (C : ℝ) (k : ℕ) (x : ℝ) :=
  (m*taylorCost*C^4) * R x^(2+4*k) * x^leftover

theorem scaled_pin {m : ℕ} {C : ℝ} (k : ℕ) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hx : 0 < x) (hR : 1 ≤ R x) (hL : (L:ℝ) ≤ m*R x^2) :
    2*T*(L:ℝ)^6*(widthAt C k x)^3/x ≤ pinCost m C T k x := by
  have hr : 0 < R x := by linarith
  calc
    _ ≤ 2*T*((m:ℝ)*R x^2)^6*(widthAt C k x)^3/x := by unfold widthAt; gcongr
    _ = _ := by
      rw [pinCost,widthAt,← cubic_exponent hx,pow_add,Nat.mul_comm 3 k,pow_mul (R x) k 3]
      ring

theorem scaled_words {m : ℕ} {C : ℝ} {γ : Type*} (t : Terms γ) (k : ℕ) (hC : 0 ≤ C)
    (hx : 0 < x) (hR : 1 ≤ R x) (hb : 0 < b) (h : x ≤ b*m*R x^2)
    (hm : t.M ≤ C*R x^k) (ha : t.bounded (widthAt C k x)) :
    |t.eval (angularLog ∘ word)/b - t.eval List.sum/b| ≤ wordError m C k x := by
  have hr : 0 < R x := by linarith
  have hc : 0 ≤ taylorCost := by unfold taylorCost; positivity
  have hd : 0 ≤ widthAt C k x := by unfold widthAt; positivity
  have he : 1/b ≤ (m:ℝ)*R x^2/x := by
    rw [div_le_div_iff₀ hb hx]; linarith only [h]
  rw [← sub_div,abs_div,abs_of_pos hb,show ∀ u : ℝ, u/b = u*(1/b) by intro u; ring]
  calc
    _ ≤ C*R x^k*(taylorCost * widthAt C k x ^ 3) * (m*R x^2/x) := by
      have h₁ := (t.error hd ha).trans (mul_le_mul_of_nonneg_right hm (by positivity))
      gcongr
    _ = _ := by
      rw [wordError,widthAt,← cubic_exponent hx,pow_add,Nat.mul_comm 4 k,pow_mul (R x) k 4]
      ring

end KSVacuum.Weak
