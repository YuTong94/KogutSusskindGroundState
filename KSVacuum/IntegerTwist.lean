import KSVacuum.FourierCenter

/-!
# The image test for arbitrary integer displacements
-/

noncomputable section
open Finset Real Filter Topology
namespace KSVacuum.CircleLog
open Uneven.Slab

variable {T U n : ℕ} {α b c a M s t : ℝ} {f g : ℝ → ℂ}
open Measurement.Fourier

theorem multiple (h : 0 < T) (m : ℤ) (s : ℝ) (i : Fin T) :
    character (T*m) (angle s i) = character (T*m) s := by
  have t : (T:ℝ) ≠ 0 := by positivity
  have b := phase_char (⟨0,h⟩ : Fin T) i s (T*m)
  simp only [phaseAt,Nat.cast_zero,neg_zero,zero_div,mul_zero,turn_zero,one_mul,sub_zero,
    Int.cast_mul,Int.cast_natCast] at b
  rw [mul_div_cancel_left₀ _ t,← Int.cast_natCast (R:=ℝ) i.val,← Int.cast_mul,turn_int,mul_one] at b
  exact b

theorem mean_low (h : 0 < T) (s : ℝ) (j : ℤ) (l : -(T:ℤ) < j) (u : j < T) :
    mean T s (character j) = if j = 0 then 1 else 0 := by
  by_cases e : j = 0
  · subst j
    simp only [↓reduceIte]
    have b : character 0 = fun _ => 1 := by funext; simp [character,wave]
    rw [b,mean_const h]
  rw [ite_eq_right e,mean_eq h]
  simpa only [smul_eq_mul,mul_one] using time_nonzero h s (1:ℂ) j l u e

theorem mean_character (h : 0 < T) (s : ℝ) (j : ℤ) :
    mean T s (character j) = if (T:ℤ) ∣ j then character j s else 0 := by
  by_cases e : (T:ℤ) ∣ j
  · rw [ite_eq_left e]
    obtain ⟨m,rfl⟩ := e
    simp only [mean,multiple h]
    exact mean_const h s _
  rw [ite_eq_right e]
  have a : j % T ≠ 0 := fun w => e (Int.dvd_of_emod_eq_zero w)
  have p : (0:ℤ) < T := by omega
  have q := Int.emod_nonneg j p.ne'
  have r := mean_low h s (j%T) (by omega) (Int.emod_lt_of_pos j p)
  rw [ite_eq_right a] at r
  have z (i : Fin T) :
      character j (angle s i) = character (T * (j/T)) s * character (j%T) (angle s i) := by
    rw [← multiple h _ _ i,char_mul,add_comm,Int.emod_add_mul_ediv]
  rw [mean]
  simp_rw [z]
  rw [← mul_sum,mul_left_comm]
  exact (congrArg (character (T * (j/T)) s * ·) r).trans (mul_zero _)

end KSVacuum.CircleLog
