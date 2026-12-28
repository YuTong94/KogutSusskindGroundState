import KSVacuum.EllipticJump

/-!
# The two cyclic time shifts in the true inverse transform
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped ComplexConjugate
open KSVacuum.Measurement.Fourier
variable {T : ℕ} [NeZero T]
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

omit [NeZero T] in
theorem wave_angle (i : Fin T) : wave (angle 0 i) = turn (i.val/(T:ℝ)) := by
  rw [angle,zero_add,wave,turn,mul_comm]

theorem step_time (d : Fin T) :
    (d+1).val = d.val+1 ∨ ((d+1).val = 0 ∧ d.val+1 = T) := by
  cases T with
  | zero => exact False.elim ((NeZero.ne 0) rfl)
  | succ n =>
    rw [Fin.val_add_one]
    split
    · subst d
      simp
    exact Or.inl rfl

theorem time_neighbor (d : Fin T) :
    timeDistance d ≤ timeDistance (d+1)+1 ∧ timeDistance (d+1) ≤ timeDistance d+1 := by
  unfold timeDistance
  rcases step_time d with h|⟨h,w⟩ <;> omega

theorem phase_previous (d i : Fin T) :
    phaseAt (d+1) i = phaseAt d i * conj (wave (angle 0 i)) := by
  rw [wave_angle,← turn_neg,phaseAt,phaseAt,← turn_add]
  rcases step_time d with h|⟨h,w⟩
  · rw [h,Nat.cast_add,Nat.cast_one]
    congr 1
    ring
  have u : (d.val:ℝ)+1 = T := by exact_mod_cast w
  have v : 0 < (T:ℝ) := by exact_mod_cast NeZero.pos T
  rw [h,Nat.cast_zero,neg_zero,zero_div,mul_zero,turn_zero]
  have a : (i.val:ℝ)*(-d.val/T) + -(i.val/(T:ℝ)) = -(i.val:ℝ) := by
    field_simp
    linarith [congrArg ((i.val:ℝ) * ·) u]
  rw [a,turn_neg,turn_integer,map_one]

theorem phase_next (d i : Fin T) :
    phaseAt (d-1) i = phaseAt d i * wave (angle 0 i) := by
  have w := phase_previous (d-1) i
  rw [sub_add_cancel] at w
  rw [w,mul_assoc,wave_unit,mul_one]

section
omit [NeZero T]

theorem coeff_map (A : E →ₗ[ℂ] G) (d : Fin T) (u : ℝ → E) :
    A (coefficient 0 d u) = coefficient 0 d (fun τ => A (u τ)) := by
  simp only [coefficient,map_smul,map_sum]

theorem coeff_add (d : Fin T) (u v : ℝ → E) :
    coefficient 0 d (fun τ => u τ + v τ) = coefficient 0 d u + coefficient 0 d v := by
  simp only [coefficient,smul_add,sum_add_distrib]

theorem coeff_sub (d : Fin T) (u v : ℝ → E) :
    coefficient 0 d (fun τ => u τ - v τ) = coefficient 0 d u - coefficient 0 d v := by
  simp only [coefficient,smul_sub,sum_sub_distrib]

theorem coeff_smul (a : ℂ) (d : Fin T) (u : ℝ → E) :
    coefficient 0 d (fun τ => a • u τ) = a • coefficient 0 d u := by
  exact (coeff_map (a • LinearMap.id) d u).symm
end

theorem coeff_next (d : Fin T) (u : ℝ → E) :
    coefficient 0 d (fun τ => wave τ • u τ) = coefficient 0 (d-1) u := by
  simp only [coefficient,phase_next,smul_smul]

theorem coeff_previous (d : Fin T) (u : ℝ → E) :
    coefficient 0 d (fun τ => conj (wave τ) • u τ) = coefficient 0 (d+1) u := by
  simp only [coefficient,phase_previous,smul_smul]

theorem coeff_cos (d : Fin T) (u : ℝ → E) :
    coefficient 0 d (fun τ => (cos τ:ℂ) • u τ) =
    ((1/2:ℝ):ℂ) • (coefficient 0 (d+1) u + coefficient 0 (d-1) u) := by
  have a (τ : ℝ) : (cos τ:ℂ) • u τ =
      ((1/2:ℝ):ℂ) • (conj (wave τ) • u τ + wave τ • u τ) := by
    rw [wave_cos,← add_smul,smul_smul]
    congr 1
    push_cast
    ring
  simp_rw [a]
  rw [coeff_smul,coeff_add,coeff_previous,coeff_next]

end KSVacuum.Uneven.Slab.Elliptic
