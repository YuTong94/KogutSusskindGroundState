import KSVacuum.CoverKernelSingle

/-!
# An explicit period threshold for preserving half the finite gap
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Sheets
variable {α C c P : ℝ}

def tentRadius (α C c : ℝ) : ℕ := ⌈1 + √(256*KSVacuum.Local.cost α 2*C/c)⌉₊

def periodFloor (α C c : ℝ) :=
  4*(tentRadius α C c:ℝ) + 1 + log (1 + 4*C/c)/α

theorem tent_cost (a : 0 < α) (b : 0 ≤ C) (g : 0 < c) :
    0 < tentRadius α C c ∧ penalty 64 (2*(tentRadius α C c:ℝ)) α * C ≤ c/4 := by
  let r := tentRadius α C c
  have u : 1 + √(256*KSVacuum.Local.cost α 2*C/c) ≤ (r:ℝ) := Nat.le_ceil _
  have m := sqrt_nonneg (256*KSVacuum.Local.cost α 2*C/c)
  have p : 0 < (r:ℝ) := by linarith
  have l := KSVacuum.Local.cost_pos a 2
  have q : 256*KSVacuum.Local.cost α 2*C/c ≤ (r:ℝ)^2 := by
    rw [← sq_sqrt (by positivity : 0 ≤ 256*KSVacuum.Local.cost α 2*C/c)]
    exact pow_le_pow_left₀ m (by linarith) _
  refine ⟨by exact_mod_cast p,?_⟩
  change penalty 64 (2*(r:ℝ)) α * C ≤ _
  unfold penalty
  have t := (div_le_iff₀ g).mp q
  field_simp
  linarith only [t]

theorem wide_of_floor (a : 0 < α) (b : 0 ≤ C) (g : 0 < c) (h : periodFloor α C c ≤ P) :
    Wide α C c P (tentRadius α C c) := by
  obtain ⟨t,q⟩ := tent_cost a b g
  unfold periodFloor at h
  have z : 0 ≤ log (1+4*C/c) / α := div_nonneg
    (log_nonneg (le_add_of_nonneg_right (by positivity))) a.le
  refine ⟨t,by linarith,?_⟩
  have u : log (1+4*C/c) / α ≤ P-2*(2*(tentRadius α C c:ℝ)) := by linarith only [h]
  have l := (div_le_iff₀ a).mp u
  rw [mul_comm _ α] at l
  have v := (log_le_iff_le_exp (by positivity)).mp l
  have r := (div_le_iff₀ g).mp ((le_add_of_nonneg_left zero_le_one).trans v)
  rw [neg_mul,exp_neg,← div_eq_inv_mul]
  have e : C / exp (α*(P-2*(2*(tentRadius α C c:ℝ)))) ≤ c/4 :=
    (div_le_iff₀ (exp_pos _)).mpr (by linarith only [r])
  linarith only [q,e]

end Sheets

end KSVacuum.Hessian.Cover
