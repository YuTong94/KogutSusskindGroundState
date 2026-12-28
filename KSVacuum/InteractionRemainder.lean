import KSVacuum.InteractionOrder

/-!
# Rootwise power of the local Taylor remainder

The power margin pays for the full logarithmic radius of the tree box.
-/

noncomputable section
open Finset Real
namespace KSVacuum.Local

variable {i j k m n r : ℕ} {p α C : ℝ}
open Weak

theorem degree_margin (l : Listed j k) :
    (4:ℝ) + 39/100 ≤ (j:ℝ)-1 + 49/100*((11-2*j:ℕ):ℝ) := by
  have h := l.orders.1
  rw [Nat.cast_sub (by omega)]
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem taylor_small (l : Listed j k) {B : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) :
    small (fun z => C * z^((j:ℝ)-1) *
      ((1+B*R z)^2 * z^((49:ℝ)/100))^(11-2*j) ≤ z^4) := by
  let d := 11-2*j
  let D := C * (1+B)^(2*d)
  have a := eventual_decay (c:=39/100) (by norm_num) D (2*d) (ε:=1) (by norm_num)
  apply ((log_large 0).and a).mono
  rintro z hz hz' ⟨b,t⟩
  have r : 1 ≤ R z := by simpa using b
  have s : 0 ≤ R z := by linarith
  have p : 1+B*R z ≤ (1+B)*R z := by linarith
  change C * z^((j:ℝ)-1) * ((1+B*R z)^2 * z^((49:ℝ)/100))^d ≤ z^4
  rw [mul_pow,← pow_mul,← rpow_mul_natCast hz.le]
  calc
    _ ≤ C * z^((j:ℝ)-1) * (((1+B)*R z)^(2*d) * z^((49:ℝ)/100*(d:ℝ))) := by gcongr
    _ = D * R z ^ (2*d) * z^((j:ℝ)-1+49/100*(d:ℝ)) := by
      rw [mul_pow,rpow_add hz]
      unfold D
      ring
    _ ≤ D * R z ^ (2*d) * z^((4:ℝ)+39/100) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hz hz'.le (degree_margin l))
        (by unfold D; positivity)
    _ = D * R z ^ (2*d) * z^((39:ℝ)/100) * z^4 := by
      rw [rpow_add hz,rpow_ofNat]
      ring
    _ ≤ z^4 := mul_le_of_le_one_left (by positivity) t

theorem exterior_small {B c z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) (h : 5 ≤ c * B) :
    z⁻¹ * exp (-c*(B*R z)) ≤ z^4 := by
  have t : 0 ≤ R z := by rw [R,one_div,log_inv]; exact neg_nonneg.mpr (log_nonpos hz.le hz')
  rw [show -c*(B*R z) = -(c*B)*R z by ring]
  apply le_trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) t)) (inv_nonneg.mpr hz.le))
  rw [R,one_div,log_inv,neg_mul_neg,show (5:ℝ) = (↑(5:ℕ):ℝ) by norm_num,
    exp_natCast_mul,exp_log hz]
  field_simp
  exact le_rfl

end KSVacuum.Local
