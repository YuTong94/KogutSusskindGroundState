import KSVacuum.RowVariance

/-!
# A uniform lower bound for the pinned quadratic frequency matrix

This proof uses cycle variance and the Hodge identity in place of the
rank-one Fourier calculation of §5.1. The coefficient 5/6 is stronger
than the claimed 4/5. No regular-history hypothesis is needed.
-/

noncomputable section
namespace KSVacuum.Hodge
open Axis

variable {N M : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : Cochain E}

omit [InnerProductSpace ℝ E] in
theorem shifted_square (a b : E) : ‖a‖^2 ≤ 6/5 * ‖b‖^2 + 6 * ‖b-a‖^2 := by
  have h : ‖a‖ ≤ ‖b‖ + ‖b-a‖ := by
    rw [norm_sub_rev]
    linarith [norm_sub_norm_le a b]
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  nlinarith [sq_nonneg (‖b‖-5*‖b-a‖)]

omit [InnerProductSpace ℝ E] in
theorem gradientEnergy_nonneg (N : ℕ) (f : Site → E) : 0 ≤ gradientEnergy N f :=
  add_nonneg (mass_nonneg _ _) (mass_nonneg _ _)

omit [InnerProductSpace ℝ E] in
theorem transverse_le (N : ℕ) (f : Site → E) (i : Axis) :
    mass N (fwd i.other f) ≤ gradientEnergy N f := by
  cases i
  · exact le_add_of_nonneg_left (mass_nonneg _ _)
  · exact le_add_of_nonneg_right (mass_nonneg _ _)

/-- The deviation term uses only the transverse gradient. -/
theorem pinned_component (r : Plan N M) (hn : 0 < N) (h : Periodic N A) (i : Axis) :
    mass N (component A i) ≤ 6/5 * ‖Linear.B r A i‖^2 +
      7/12 * (N:ℝ)^2 * gradientEnergy N (component A i) := by
  have hv := square_variance hn (periodic_component h i) i
  have hb := (B_deviation r hn h i).trans (mul_le_mul_of_nonneg_left
    (transverse_le N (component A i) i) (by positivity : 0 ≤ (N:ℝ)^2/12))
  have hs := shifted_square (Cycle.mean N (rowTotal N (component A i) i)) (Linear.B r A i)
  linarith

def pinMass (r : Plan N M) (A : Cochain E) : ℝ :=
  ‖Linear.B r A x‖^2 + ‖Linear.B r A y‖^2

def stiffness (r : Plan N M) (α : ℝ) (A : Cochain E) : ℝ :=
  (N : ℝ)^2 * mass N (curl A) + α * pinMass r A

theorem pinned_control (r : Plan N M) (hn : 0 < N) (h : Periodic N A)
    (ho : Orthogonal N A) :
    totalMass N A ≤ 6/5 * pinMass r A + 7/12 * (N:ℝ)^2 * mass N (curl A) := by
  rw [← orthogonal_energy hn h ho, pinMass, totalMass]
  linarith [pinned_component r hn h x, pinned_component r hn h y]

/-- Lower bound on the squared frequency, valid for all strengths in [0,1]. -/
theorem coercive (r : Plan N M) (hn : 0 < N) (h : Periodic N A) (ho : Orthogonal N A)
    {α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1) :
    (5*α/6) * totalMass N A ≤ stiffness r α A := by
  have k := mul_le_mul_of_nonneg_left (pinned_control r hn h ho) ha
  have hc : 0 ≤ (N:ℝ)^2 * mass N (curl A) := mul_nonneg (sq_nonneg _) (mass_nonneg _ _)
  rw [stiffness]
  linarith [mul_le_mul_of_nonneg_right ha' hc]

omit [InnerProductSpace ℝ E] in
theorem totalMass_pos (hn : 0 < N) (h : Periodic N A) (ha : A ≠ 0) : 0 < totalMass N A := by
  have hx := mass_nonneg N (component A x)
  have hy := mass_nonneg N (component A y)
  apply lt_of_le_of_ne (add_nonneg hx hy)
  intro e
  obtain ⟨ex,ey⟩ := (add_eq_zero_iff_of_nonneg hx hy).mp e.symm
  apply ha
  funext v i
  cases i
  · exact (mass_zero hn (periodic_component h x)).mp ex v
  · exact (mass_zero hn (periodic_component h y)).mp ey v

theorem rayleigh_lower (r : Plan N M) (hn : 0 < N) (h : Periodic N A)
    (ho : Orthogonal N A) (ha : A ≠ 0) {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1) :
    5*α/6 ≤ stiffness r α A / totalMass N A := by
  rw [le_div_iff₀ (totalMass_pos hn h ha)]
  exact coercive r hn h ho hα hα'

/-- The strict numerical inequality at the end of §5.1. -/
theorem oscillator_lower (r : Plan N M) (hn : 0 < N) (h : Periodic N A)
    (ho : Orthogonal N A) (ha : A ≠ 0) :
    4/5 < stiffness r 1 A / totalMass N A :=
  lt_of_lt_of_le (by norm_num) (rayleigh_lower r hn h ho ha zero_le_one le_rfl)

theorem small_strength_lower (r : Plan N M) (hn : 0 < N) (h : Periodic N A)
    (ho : Orthogonal N A) {α : ℝ} (ha : 1/4 ≤ α) (ha' : α ≤ 1) :
    5/24 * totalMass N A ≤ stiffness r α A := by
  have h0 : 0 ≤ totalMass N A := add_nonneg (mass_nonneg _ _) (mass_nonneg _ _)
  exact (mul_le_mul_of_nonneg_right (by linarith : 5/24 ≤ 5*α/6) h0).trans
    (coercive r hn h ho (by linarith) ha')

end KSVacuum.Hodge
