import KSVacuum.MicroHeatRefineStep

/-!
# A convolution error estimate that retains the total free time
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Function (uncurry)
variable {I : Type} [Fintype I]

/-- Only one half in each summand has the altered time. The other half remains
dominated by the physical free kernel. -/
theorem propagate_error {F G : FieldKernel I} {r t C : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hF : Continuous (uncurry F)) (hG : Continuous (uncurry G))
    (u : ∀ P Q, F P Q ∈ Set.Icc 0 (freeDensity t P Q))
    (v : ∀ P Q, G P Q ∈ Set.Icc 0 (freeDensity t P Q))
    (b : ∀ P Q, |F P Q - G P Q| ≤ C * freeDensity r P Q)
    (P Q : LinkField I) :
    |fieldChain F F P Q - fieldChain G G P Q| ≤ (2*C) * freeDensity (r+t) P Q := by
  have f := free_continuous (I := I) hr
  have g := free_continuous (I := I) ht
  have i := field_integrable f g P Q
  have j := field_integrable g f P Q
  have d : Integrable (fun Z => freeDensity r P Z * freeDensity t Z Q +
      freeDensity t P Z * freeDensity r Z Q) (lawField I) := i.add j
  apply (integrate_defect (field_integrable hF hF P Q) (field_integrable hG hG P Q)
    d (C := C) (fun Z => propagate_point (b P Z) (b Z Q)
      (u Z Q).1 (u Z Q).2 (v P Z).1 (v P Z).2)).trans_eq
  rw [integral_add i j]
  change C * (fieldChain (freeDensity _) (freeDensity _) P Q +
    fieldChain (freeDensity _) (freeDensity _) P Q) = _
  rw [freeChain hr ht,freeChain ht hr,add_comm t r]
  ring

def errorTime (n : ℕ) (t : ℝ) := t + 35*t / (2:ℝ)^n

theorem errorTime_zero (t : ℝ) : errorTime 0 t = 36*t := by unfold errorTime; ring

theorem errorTime_step (n : ℕ) (a s : ℝ) :
    errorTime (n+1) (a*s) = errorTime n (a*(s/2)) + a*(s/2) := by
  rw [errorTime,errorTime,pow_succ]
  ring

theorem errorTime_bounds {t : ℝ} (ht : 0 < t) (n : ℕ) :
    t ≤ errorTime n t ∧ errorTime n t ≤ 36*t := by
  unfold errorTime
  have d : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  exact ⟨le_add_of_nonneg_right (by positivity),
    (add_le_add le_rfl (div_le_self (by positivity) d)).trans_eq (by ring)⟩

theorem unitError_half (a s K : ℝ) :
    2 * unitError I a K (s/2) = unitError I a K s * √(1/2) := by
  unfold unitError
  rw [show a*(s/2/2) = (1/2)*(a*(s/2)) by ring,sqrt_mul (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

end KSVacuum.Physical.PW.Micro
