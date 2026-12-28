import KSVacuum.Tilt
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Terminal trace estimates

Given the density description on regular histories, integrate its
upper bound and its lower bound on a small product ball. Keep separate
the discarded fraction and the bounded change of path weight.
-/

noncomputable section
open MeasureTheory Real Filter Set
namespace KSVacuum.Transfer

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ}
  {b p E B U Z₀ Z : ℝ}

omit [MeasurableSpace Ω] in
theorem bounded_weight {a : ℝ} (ha : 0 ≤ a) (hb : a * 16 ≤ b)
    {V : Ω → ℝ} (hv : ∀ ω, V ω ∈ Icc 0 16) (ω : Ω) :
    Tilt.weight a V ω ∈ Icc (exp (-b)) 1 :=
  ⟨exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (hv ω).2 ha]),
    Tilt.weight_le (fun ω => (hv ω).1) ha ω⟩

theorem pin_cost {t x x₀ u : ℝ} (ht : 0 < t) (hu : u ∈ Icc (0:ℝ) 1)
    (hx : 0 < x₀) (h : x₀ ≤ x) :
    0 ≤ t*u/x^2 ∧ t*u/x^2 * 16 ≤ 16*t/x₀^2 := by
  have hu' := hu.1
  have hx' := hx.trans_le h
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) (by linarith [mul_le_mul_of_nonneg_left hu.2 ht.le])
    (by positivity) (by nlinarith)

/-- Feynman–Kac comparison for any event, given the bounded density
of the tilt with respect to the unpinned path measure. -/
theorem bounded_event [IsFiniteMeasure μ] (hw : ∀ᵐ ω ∂μ, w ω ∈ Icc (exp (-b)) 1)
    (hi : Integrable w μ) (A : Set Ω) :
    (∫ ω in A, w ω ∂μ) ∈ Icc (exp (-b) * μ.real A) (μ.real A) := by
  have k := ae_restrict_of_ae (s := A) hw
  constructor
  · have h := integral_mono_ae (integrable_const (exp (-b))) hi.integrableOn
      (k.mono fun _ h => h.1)
    simpa [mul_comm] using h
  · have h := integral_mono_ae hi.integrableOn (integrable_const (1:ℝ))
      (k.mono fun _ h => h.2)
    simpa using h

theorem event_fraction [IsFiniteMeasure μ] (hw : ∀ᵐ ω ∂μ, w ω ∈ Icc (exp (-b)) 1)
    (hi : Integrable w μ) (hz : 0 < μ.real univ)
    {A : Set Ω} (hA : μ.real A ≤ p * μ.real univ) :
    (∫ ω in A, w ω ∂μ) / (∫ ω, w ω ∂μ) ≤ exp b * p := by
  have he := (bounded_event hw hi univ).1
  rw [setIntegral_univ] at he
  have hp : 0 ≤ p := nonneg_of_mul_nonneg_left (measureReal_nonneg.trans hA) hz
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) he)]
  refine (bounded_event hw hi A).2.trans (hA.trans (le_trans ?_
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ exp b * p))))
  rw [exp_neg]
  field_simp
  exact le_rfl

theorem terminal_mass [IsProbabilityMeasure μ] {A : Set Ω}
    (hi : Integrable w μ)
    (hw : ∀ᵐ ω ∂μ, w ω ∈ Icc 0 (exp (U + E)))
    (hl : ∀ᵐ ω ∂μ.restrict A, exp (U - E) ≤ w ω)
    (hm : exp (-B) ≤ μ.real A) :
    (∫ ω, w ω ∂μ) ∈ Icc (exp (U-E-B)) (exp (U+E)) := by
  constructor
  · have e := integral_mono_ae (integrable_const (exp (U-E))) hi.integrableOn hl
    rw [setIntegral_const, smul_eq_mul] at e
    rw [sub_eq_add_neg (U-E), add_comm, exp_add]
    exact (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans
      (e.trans (setIntegral_le_integral hi (hw.mono fun _ k => k.1)))
  · simpa using integral_mono_ae hi (integrable_const (exp (U+E))) (hw.mono fun _ h => h.2)

/-- Quantities entering the estimate at the first stopping scale.
The exponential factor U includes the full extensive scalar. -/
structure FirstScale (Z U E B b : ℝ) : Prop where
  mass : ∃ Z₀ W : ℝ, W ∈ Icc (exp (U-E-B)) (exp (U+E)) ∧
    W ≤ Z₀ ∧ Z₀/2 ≤ W ∧ Z ∈ Icc (exp (-b)*Z₀) Z₀

theorem FirstScale.bounds (h : FirstScale Z U E B b) :
    U - (E+B+b) ≤ log Z ∧ log Z ≤ U + (E + log 2) := by
  obtain ⟨Z₀,W,hw,h₁,h₂,hz⟩ := h.mass
  have hk : exp (U - (E+B+b)) ≤ Z := by
    rw [show U-(E+B+b) = -b+(U-E-B) by ring, exp_add]
    exact (mul_le_mul_of_nonneg_left (hw.1.trans h₁) (exp_pos _).le).trans hz.1
  have hp := (exp_pos _).trans_le hk
  rw [← exp_le_exp, exp_log hp]
  refine ⟨hk, ?_⟩
  rw [← exp_le_exp, exp_log hp, ← add_assoc, exp_add, exp_log (by norm_num : (0:ℝ) < 2)]
  linarith [hw.2,hz.2]

end KSVacuum.Transfer
