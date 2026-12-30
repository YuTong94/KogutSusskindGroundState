import KSVacuum.WeakSymbolProbe
import KSVacuum.WeakGaussianImageRow

/-!
# Continuity and finite-order approximation of a one-cell twist
-/

noncomputable section
open Finset Matrix Filter Topology Real
open scoped Classical ComplexConjugate
namespace KSVacuum.CircleLog.Probe
open Uneven.Slab

open Weak.Gaussian.Cells
variable {I : Type} [Fintype I] {H : Kernel I} {α B : ℝ}

theorem rational_rotation (q : ℚ) :
    (rotate (2*π*q) ^ (q.den:ℤ)) = 1 := by
  have e : character q.den (2*π*q) = 1 := by
    have d : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have z : ((q.den:ℤ):ℝ)*(2*π*q) = 2*π*q.num := by
      rw [Int.cast_natCast,Rat.cast_def]
      field_simp
    rw [character,z,wave,mul_comm]
    exact turn_int q.num
  apply Subtype.ext
  rw [powers,e,matrix_one]
  rfl

theorem all_rotations {P : ℝ → Prop} (closed : IsClosed {t | P t})
    (h : ∀ (t : ℝ) (T : ℕ), 0 < T → (rotate t ^ (T:ℤ)) = 1 → P t) (t : ℝ) : P t := by
  have e : ∀ x : ℝ, P (2*π*x) := by
    intro x
    refine Rat.denseRange_cast.induction_on (p := fun v : ℝ => P (2*π*v)) x
      (closed.preimage (continuous_const.mul continuous_id')) ?_
    exact fun q => h _ _ q.den_pos (rational_rotation q)
  simpa only [mul_div_cancel₀ _ (show 2*π ≠ 0 by positivity)] using e (t/(2*π))

theorem power_cont (m : ℤ) (i j : Fin 3) :
    Continuous (fun t => (rotate t ^ m).val i j) := by
  simp_rw [powers]
  fin_cases i <;> fin_cases j <;> simp [matrix,character,wave] <;> fun_prop

theorem continuous_entry (ha : 0 ≤ α) (h : Localized α B (complexKernel H))
    (i j : Space I 1 × Fin 3) :
    Continuous (fun t => spatial 1 (rotate t) H i j) := by
  refine continuous_tsum (f := fun m t => portion 1 (rotate t)
    (fun k => H k i.1.1 j.1.1) (i.1.2.val-j.1.2.val:ℤ) i.2 j.2 m)
      (fun m => ?_) (h.entry i.1.1 j.1.1) (fun m t => ?_)
  · simp only [portion,Nat.cast_one,one_dvd,↓reduceIte,Int.ediv_one]
    exact continuous_const.mul (power_cont _ _ _)
  · simp only [portion,Nat.cast_one,one_dvd,↓reduceIte,Int.ediv_one,Real.norm_eq_abs,
      cost,complexKernel,cx_apply,Complex.norm_real,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (orthogonal _ _ _)).trans
      (le_mul_of_one_le_left (abs_nonneg _) (one_le_exp (by positivity)))

theorem continuous_energy (ha : 0 ≤ α) (h : Localized α B (complexKernel H))
    (z : Space I 1 × Fin 3 → ℝ) :
    Continuous (fun t => z ⬝ᵥ (spatial 1 (rotate t) H *ᵥ z)) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul
    (continuous_finsetSum _ fun _ _ => (continuous_entry ha h _ _).mul continuous_const)

end KSVacuum.CircleLog.Probe
