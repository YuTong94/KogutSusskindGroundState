import KSVacuum.FlaggedState
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Operator ceilings for the time steps

Here the spin ceiling enters the bound on the full kinetic operator.
It is the same for either choice of sector.
-/

noncomputable section
open Module
open scoped InnerProductSpace
namespace KSVacuum.Physical.Ramp
open Poly Adiabatic
attribute [local instance] complete
set_option maxRecDepth 4000

variable {N m n S : ℕ} {hn : 0 < N} {j : Sector} {hm : 1 < m}
  {X x t u : ℝ}

theorem electric_ceiling (hn : 0 < N) (j : Sector) (n : ℕ) :
    ‖electricOp (embed hn j n)‖ ≤ ceiling N n := by
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ (kinetic_symmetric _)]
  apply ciSup_le
  intro v
  rw [ContinuousLinearMap.rayleighQuotient,abs_div,abs_sq,
    ContinuousLinearMap.reApplyInnerSelf,inner_re_symm]
  change |RCLike.re ⟪v,kinetic (embed hn j n) v⟫_ℂ| / ‖v‖^2 ≤ _
  rw [kinetic_form,RCLike.re_to_complex,Complex.ofReal_re,abs_of_nonneg (casimir_nonneg _)]
  by_cases h : v = 0
  · rw [h,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),div_zero]
    unfold ceiling Test.weight
    positivity
  exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr h))).mpr (embed_bound v)

theorem ceiling_power (hS : 2 ≤ S) (hN : N ≤ S) :
    ceiling N (twiceSpin S) ≤ 4*(S:ℝ)^474 := by
  have p : 1 ≤ (S:ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
  have e : 2*(S:ℝ)^236+2 ≤ 4*(S:ℝ)^236 := by
    linarith only [one_le_pow₀ (n := 236) p]
  unfold ceiling Test.weight twiceSpin
  push_cast
  calc
    _ ≤ 2*(S:ℝ)^2 * (2*(S:ℝ)^236 * (4*(S:ℝ)^236)/4) := by gcongr
    _ = _ := by ring

def kineticLimit (X : ℝ) (S : ℕ) := 2*X*(S:ℝ)^474
def potentialLimit (X : ℝ) (S : ℕ) := 24*D X*(S:ℝ)^132
def K (hn : 0 < N) (j : Sector) (n : ℕ) (x : ℝ) :=
  (x/2) • electricOp (embed hn j n)
def V (hn : 0 < N) (j : Sector) (n : ℕ) (hm : 1 < m) (x u : ℝ) :=
  x⁻¹ • raw (embed hn j n) hm u

theorem K_symm (hn : 0 < N) (j : Sector) (n : ℕ) (x : ℝ) :
    (K hn j n x).toLinearMap.IsSymmetric := by
  rw [K,RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact (kinetic_symmetric (embed hn j n)).smul (Complex.conj_ofReal _)

theorem K_bound (hn : 0 < N) (j : Sector) (hS : 2 ≤ S) (hN : N ≤ S)
    (hx : 0 ≤ x) (hl : x ≤ X) :
    ‖K hn j (twiceSpin S) x‖ ≤ kineticLimit X S := by
  have p := hx.trans hl
  rw [K,norm_smul,Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul (div_le_div_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 2))
    ((electric_ceiling hn j _).trans (ceiling_power hS hN)) (norm_nonneg _) (by positivity)).trans_eq
  unfold kineticLimit
  ring

theorem V_bound (hn : 0 < N) (j : Sector) (n : ℕ) (hm : 1 < m)
    (hX : 0 < X) (hS : 2 ≤ S) (hN : N ≤ S) (hx : initial X S ≤ x)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ‖V hn j n hm x u‖ ≤ potentialLimit X S := by
  have a := (initial_range hX hS).1
  have b := a.trans_le hx
  rw [V,norm_smul,norm_inv,Real.norm_of_nonneg b.le]
  apply le_trans _ (budget_power hX hS hN)
  rw [budget,div_eq_inv_mul]
  exact mul_le_mul (inv_anti₀ a hx) (raw_bound _ _ hu hu') (norm_nonneg _) (by positivity)

end KSVacuum.Physical.Ramp
