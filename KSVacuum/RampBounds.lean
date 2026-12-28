import KSVacuum.RelativeRamp

/-!
# Bounds on the noncommuting part of the ramp derivative

All bounds are uniform over the compressed space. In particular the
dimension of that space and its kinetic ceiling play no role.
-/

noncomputable section
open Module Set
namespace KSVacuum.Physical.Ramp

variable {N m : ℕ} {hn : 0 < N} {j : Sector}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (U : E →ₗᵢ[ℂ] States hn j) (hm : 1 < m)
  {a X t : ℝ} {S : ℕ}
attribute [local instance] complete

theorem rate_bound (ha : 0 < a) (h : a ≤ X) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖rate a X t‖ ≤ X/a := by
  have e := (affine_range h ht).1
  have p := sub_nonneg.mpr h
  have k := ha.trans_le e
  rw [rate,Real.norm_of_nonneg (by positivity)]
  exact div_le_div₀ (ha.le.trans h) (sub_le_self _ ha.le) ha e

theorem first_bounds (ha : 0 < a) (h : a ≤ X) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖firstV U hm a X t‖ ≤ 2*X/a^2*(8*(N:ℝ)^4+16) ∧
    ‖firstV' U hm a X t‖ ≤ 4*X^2/a^3*(8*(N:ℝ)^4+16) := by
  have e := (affine_range h ht).1
  have p := sub_nonneg.mpr h
  have k := ha.trans_le e
  have l := ha.trans_le h
  have d := sub_le_self X ha.le
  constructor
  · rw [firstV,norm_smul,neg_mul,neg_div,norm_neg,Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul _ (raw_bound U hm zero_le_one le_rfl) (norm_nonneg _) (by positivity)
    gcongr
  · rw [firstV',norm_smul,Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul _ (raw_bound U hm zero_le_one le_rfl) (norm_nonneg _) (by positivity)
    gcongr

theorem second_bound (hX : 0 < X) :
    ‖secondV U hm X‖ ≤ 16/X := by
  rw [secondV,norm_smul,norm_neg,norm_inv,Real.norm_of_nonneg hX.le,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((sandwich_bound _ _).trans (pinOp_norm _ _)) (by positivity)

def D (X : ℝ) := (1+X)/X

theorem initial_inv (X : ℝ) (S : ℕ) :
    (initial X S)⁻¹ = D X * (S:ℝ)^128 := by
  rw [initial,inv_div,div_eq_mul_inv,inv_div,mul_comm,D]

theorem raw_power (hS : 2 ≤ S) (hN : N ≤ S) :
    8*(N:ℝ)^4+16 ≤ 24*(S:ℝ)^4 := by
  have p : (N:ℝ)^4 ≤ (S:ℝ)^4 := by gcongr
  have l : 1 ≤ (S:ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
  linarith only [p,one_le_pow₀ (n := 4) l]

set_option maxRecDepth 4000 in
theorem scheduled_bounds (hX : 0 < X) (hS : 2 ≤ S) (hN : N ≤ S) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖rate (initial X S) X t‖ ≤ X * D X * (S:ℝ)^128 ∧
    ‖firstV U hm (initial X S) X t‖ ≤ 48 * X * (D X)^2 * (S:ℝ)^260 ∧
    ‖firstV' U hm (initial X S) X t‖ ≤ 96 * X^2 * (D X)^3 * (S:ℝ)^388 := by
  obtain ⟨ha,h⟩ := initial_range hX hS
  have l : initial X S ≤ X := h.trans (half_le_self hX.le)
  obtain ⟨e,f⟩ := first_bounds U hm ha l ht
  refine ⟨(rate_bound ha l ht).trans_eq ?_,e.trans ?_,f.trans ?_⟩
  · rw [div_eq_mul_inv,initial_inv X,mul_assoc]
  · apply (mul_le_mul_of_nonneg_left (raw_power hS hN)
      (by positivity : 0 ≤ 2*X/(initial X S)^2)).trans_eq
    rw [div_eq_mul_inv,← inv_pow,initial_inv X]
    ring
  · apply (mul_le_mul_of_nonneg_left (raw_power hS hN)
      (by positivity : 0 ≤ 4*X^2/(initial X S)^3)).trans_eq
    rw [div_eq_mul_inv,← inv_pow,initial_inv X]
    ring

end KSVacuum.Physical.Ramp
