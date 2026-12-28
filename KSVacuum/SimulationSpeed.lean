import KSVacuum.SimulationCeiling

/-!
# A valid full speed bound for the splitting argument

The first speed grows with the kinetic cutoff. The time stepping
schedule still has enough slack for this bound.
-/

noncomputable section
open Module
namespace KSVacuum.Physical.Ramp
open Poly Adiabatic
attribute [local instance] complete
set_option maxRecDepth 4000

variable {N m S : ℕ} {hn : 0 < N} {j : Sector} (hm : 1 < m) {X t : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (U : E →ₗᵢ[ℂ] States hn j)

def speedCoeff (X : ℝ) := 2*X+24*X*(D X)^2+16/X
def speedLimit (X : ℝ) (S : ℕ) := speedCoeff X * (S:ℝ)^474

theorem up_speed (hE : ‖electricOp U‖ ≤ 4*(S:ℝ)^474) (hX : 0 < X) (hS : 2 ≤ S) (hN : N ≤ S) (ht : t ∈ interval) :
    ∃ d, HasDerivWithinAt (up U hm (initial X S) X) d interval t ∧
      ‖d‖ ≤ speedLimit X S := by
  obtain ⟨ha,h⟩ := initial_range hX hS
  have l := h.trans (half_le_self hX.le)
  have e := (affine_range l ht).1
  have k := ha.trans_le e
  have p := sub_nonneg.mpr l
  have v := sub_le_self X ha.le
  have s : 1 ≤ (S:ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
  refine ⟨_,(first_deriv _ _ k).hasDerivWithinAt,?_⟩
  rw [velocity]
  apply (norm_sub_le _ _).trans
  have b : (X-initial X S)/affine (initial X S) X t ^ 2 * (8*(N:ℝ)^4+16) ≤
      24*X*(D X)^2 * (S:ℝ)^474 := by
    calc
      _ ≤ X/(initial X S)^2 * (24*(S:ℝ)^4) :=
        mul_le_mul (by gcongr) (raw_power hS hN) (by positivity) (by positivity)
      _ = 24*X*(D X)^2 * (S:ℝ)^260 := by
        rw [div_eq_mul_inv,← inv_pow,initial_inv]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s (by decide)) (by positivity)
  unfold speedLimit speedCoeff
  rw [add_mul,add_mul]
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply add_le_add
  · rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    apply (mul_le_mul (div_le_div_of_nonneg_right v (by norm_num : (0:ℝ) ≤ 2))
      hE (norm_nonneg _) (by positivity)).trans_eq
    ring
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (raw_bound _ _ zero_le_one le_rfl) (by positivity)).trans b

theorem down_speed (hX : 0 < X) (hS : 2 ≤ S) (t : ℝ) :
    ∃ d, HasDerivWithinAt (down U hm X) d interval t ∧
      ‖d‖ ≤ speedLimit X S := by
  have s : 1 ≤ (S:ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
  refine ⟨_,(relative_second _ _ _ _).hasDerivWithinAt,?_⟩
  rw [zero_smul,zero_add]
  exact (second_bound _ _ hX).trans ((le_add_of_nonneg_left (by positivity :
    0 ≤ 2*X+24*X*(D X)^2)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ s)))

end KSVacuum.Physical.Ramp
