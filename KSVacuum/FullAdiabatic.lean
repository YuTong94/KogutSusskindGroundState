import KSVacuum.FullDerivative

/-!
# Transport at time S to the power 1000 using the full derivative bound
-/

noncomputable section
open Filter Module
namespace KSVacuum.Physical.Ramp
open Poly Adiabatic
attribute [local instance] complete
set_option maxRecDepth 8000

variable {N m n S : ℕ} {hn : 0 < N} {j : Sector}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {U : E →ₗᵢ[ℂ] States hn j} {hm : 1 < m}
  {X g a ν t x u : ℝ}

theorem full_loss {L M K z : ℝ} (hm : 0 ≤ M) (hk : 0 ≤ K) (hs : 1 ≤ z) :
    loss (z^1000) L 0 (M*z^474) (K*z^388) ≤ overhead L 0 M K / z^52 := by
  have p := zero_lt_one.trans_le hs
  have h := numerator_bound (L := L) (b := 0) (le_refl _) hm hk
    (one_le_pow₀ (n := 474) hs) (le_refl _)
    (show z^388 ≤ (z^474)^2 by rw [← pow_mul]; exact pow_le_pow_right₀ hs (by decide))
  rw [zero_mul] at h
  rw [loss,overhead]
  apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ z^1000)).trans_eq
  rw [← pow_mul,show 1000 = 474*2+52 by decide,pow_add]
  field_simp

def fullConstant (X g : ℝ) := 2 * (overhead g⁻¹ 0 (16/X) 0 +
  overhead g⁻¹ 0 (speedCoeff X) (accelerationCoeff X))

theorem fullConstant_nonneg (hX : 0 < X) (hg : 0 < g) :
    0 ≤ fullConstant X g := by
  unfold fullConstant overhead cost speedCoeff accelerationCoeff D
  positivity

theorem Along.full_schedule (hd : 2 ≤ finrank ℂ E) (h : Along U hm (initial X S) X g)
    (hE : ‖electricOp U‖ ≤ 4*(S:ℝ)^474) (hS : 2 ≤ S) (hN : N ≤ S) :
    Follows U hm hd (initial X S) X ((S:ℝ)^1000) (fullConstant X g/(S:ℝ)^52) := by
  have s : 1 ≤ (S:ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
  have p := zero_lt_one.trans_le s
  have hX := h.start.trans_le h.le
  have hg := h.positive
  apply (h.both hd (by positivity : 0 < (S:ℝ)^1000) (full_data U hm hE hX hS hN)).mono
  have h₁ : loss ((S:ℝ)^1000) g⁻¹ 0 (16/X) 0 ≤ overhead g⁻¹ 0 (16/X) 0 / (S:ℝ)^52 :=
    div_le_div_of_nonneg_left (overhead_nonneg (by positivity) le_rfl (by positivity) le_rfl)
      (by positivity) (pow_le_pow_right₀ s (by decide))
  have h₂ := full_loss (L := g⁻¹) (by unfold speedCoeff D; positivity : 0 ≤ speedCoeff X)
    (by unfold accelerationCoeff D; positivity : 0 ≤ accelerationCoeff X) s
  rw [fullConstant,mul_add,add_div,mul_div_assoc,mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
    (mul_le_mul_of_nonneg_left h₂ (by norm_num))

theorem Along.full_cutoff
    (hd : 2 ≤ finrank ℂ (band hn j (twiceSpin S)))
    (h : Along (embed hn j (twiceSpin S)) hm (initial X S) X g)
    (hS : 2 ≤ S) (hN : N ≤ S) :
    Follows (embed hn j (twiceSpin S)) hm hd (initial X S) X ((S:ℝ)^1000)
      (fullConstant X g/(S:ℝ)^52) :=
  h.full_schedule hd ((electric_ceiling hn j _).trans (ceiling_power hS hN)) hS hN

end KSVacuum.Physical.Ramp
