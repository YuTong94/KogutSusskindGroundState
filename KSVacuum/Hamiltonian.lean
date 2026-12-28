import KSVacuum.PhysicalPotential
import KSVacuum.VariationalGap

/-!
# Equation (1) on the physical and full form domains

The gap here is a number defined by the manuscript's data alone. No
spectral sequence or diagonalization certificate enters the definition.
-/

noncomputable section
open MeasureTheory
namespace KSVacuum.Physical

variable {m N : ℕ} (hn : 0 < N) (hm : 1 < m) {j : Sector} {x u : ℝ}

def form (j : Sector) (x u : ℝ) (v : States hn j) :=
  x/2 * casimir v + (expectation (mag hn) v.val + u*expectation (pin hn hm) v.val)/x

def gap (x u : ℝ) := Variational.gap (form hn hm .physical x u)

abbrev Diagonal (j : Sector) (x u : ℝ) (S : HeatSpectrum) :=
  SpectralForm (States hn j) (form hn hm j x u) S.level

theorem gap_eq {S : HeatSpectrum} (d : Diagonal hn hm .physical x u S) :
    gap hn hm x u = S.gap := (Variational.spectrum d).2.2

theorem forget_form (x u : ℝ) (v : States hn .physical) :
    form hn hm .full x u (forget hn v) = form hn hm .physical x u v := rfl

theorem endpoint {m' : ℕ} (hm' : 1 < m') (x : ℝ) :
    form hn hm j x 0 = form hn hm' j x 0 := by
  funext v
  simp [form]

theorem nonnegative (hx : 0 < x) (hu : 0 ≤ u) (v : States hn j) :
    0 ≤ form hn hm j x u v := by
  have h₁ := (magnetic_energy hn v.val).1
  have h₂ := (pin_energy hn hm v.val).1
  have h₃ := casimir_nonneg v
  unfold form
  positivity

theorem upper (hx : 0 < x) (hu : u ≤ 1) (v : States hn j) :
    form hn hm j x u v ≤ x/2 * casimir v + (8*(N:ℝ)^4+16)/x*‖v‖^2 := by
  obtain ⟨h₁,h₂⟩ := pin_energy hn hm v.val
  have e := (mul_le_of_le_one_left h₁ hu).trans h₂
  rw [form,div_mul_eq_mul_div (8*(N:ℝ)^4+16),add_mul]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (add_le_add (magnetic_energy hn v.val).2 e) hx.le)

def variation (N : ℕ) (x u y v : ℝ) :=
  |1/y - (y/x)/x| * (8*(N:ℝ)^4) + |v/y - (y/x)*(u/x)| * 16

theorem variation_bound (hx : 0 < x) (u y v : ℝ) (w : States hn j) :
    |form hn hm j y v w - y/x * form hn hm j x u w| ≤ variation N x u y v * ‖w‖^2 := by
  obtain ⟨hm₁,hm₂⟩ := magnetic_energy hn w.val
  obtain ⟨hp₁,hp₂⟩ := pin_energy hn hm w.val
  have eq : form hn hm j y v w - y/x * form hn hm j x u w =
      (1/y - (y/x)/x) * expectation (mag hn) w.val +
      (v/y - (y/x)*(u/x)) * expectation (pin hn hm) w.val := by
    unfold form
    have h : y/x*x = y := div_mul_cancel₀ y hx.ne'
    linear_combination -casimir w / 2 * h
  rw [eq,variation,add_mul,mul_assoc _ (8*(N:ℝ)^4),mul_assoc _ 16]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hm₁,abs_of_nonneg hp₁]
  exact add_le_add (mul_le_mul_of_nonneg_left hm₂ (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hp₂ (abs_nonneg _))

theorem compare {y v : ℝ} {S T : HeatSpectrum} (hx : 0 < x) (hy : 0 < y)
    (h : Diagonal hn hm j x u S) (k : Diagonal hn hm j y v T) :
    |T.gap - y/x*S.gap| ≤ 2 * variation N x u y v := by
  obtain ⟨a,b⟩ := Variational.compare h.discrete k.discrete (div_nonneg hy.le hx.le)
    (variation_bound hn hm hx u y v)
  unfold HeatSpectrum.gap
  rw [mul_sub,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith)

end KSVacuum.Physical
