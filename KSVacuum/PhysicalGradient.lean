import KSVacuum.LinkDirections

/-!
# The multiplier P = P_N/x in the insertion formula

This connects the real quaternion pin, with its fixed polynomial
smoothing, to the directional Laplacian calculation.
-/

noncomputable section
namespace KSVacuum

def physicalPin (m : ℕ) (hm : 1 < m) (N : ℕ) (x : ℝ) (A : Links) : ℝ :=
  pinN m hm N Smoothing.profile A / x

variable (m : ℕ) (hm : 1 < m) {N : ℕ} (hn : 0 < N)

theorem physicalPin_bounds {x : ℝ} (hx : 0 < x) {A : Links} (ha : Ball A) :
    0 ≤ physicalPin m hm N x A ∧ physicalPin m hm N x A ≤ 16 / x := by
  obtain ⟨h,k⟩ := (Plan.manuscript m hm N).2.pin_bounds Smoothing.profile ha
  exact ⟨div_nonneg h hx.le, div_le_div_of_nonneg_right k hx.le⟩

theorem smooth_physicalPin (x : ℝ) (A : Links) :
    ContDiff ℝ 2 (physicalPin m hm N x ∘ angularChart hn A) := by
  have h := (smooth_angularChart hn A).on_pin (Plan.manuscript m hm N).2
  exact (h.div_const x).of_le (by norm_num)

theorem regular_physicalPin (x : ℝ) (A : Links) :
    (linkDirections hn A).Regular (physicalPin m hm N x) :=
  chart_regular hn (smooth_physicalPin m hm hn x A)

theorem physicalPin_double (x δ α : ℝ) (A : Links) (V : Links → ℝ) {f : Links → ℝ}
    (hf : (linkDirections hn A).Regular f) :
    let v := linkDirections hn A
    let P := physicalPin m hm N x
    v.double x V (Directions.insertion δ α P) f =
      α^2 * δ^2 / 4 * (x * v.gradientSq P) * Real.exp (-α*δ * P A) * f A :=
  (linkDirections hn A).double_insertion x δ α V (regular_physicalPin m hm hn x A) hf

theorem physicalPin_partials {x : ℝ} (hx : 0 < x) {A : Links} {K : ℝ}
    (h : ∀ V, Angular V → Periodic N V →
      ∃ d, HasDerivAt (fun t => pinN m hm N Smoothing.profile (perturb A V t)) d 0 ∧
        d^2 ≤ K * energy N V) :
    x * (linkDirections hn A).gradientSq (physicalPin m hm N x) ≤ K / x := by
  have e : (linkDirections hn A).gradientSq (physicalPin m hm N x) ≤ K / x^2 := by
    apply partials_bound hn ((smooth_physicalPin m hm hn x A).differentiable (by norm_num) 0)
    intro V hv vp
    obtain ⟨d,hd,hk⟩ := h V hv vp
    unfold physicalPin
    rw [(hd.div_const x).deriv, div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hk (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left e hx.le).trans_eq
  field_simp

theorem physicalPin_gradient {x : ℝ} (hx : 0 < x) {A : Links} {δ : ℕ → ℝ}
    (ha : Unitary A) (hp : Periodic N A)
    (hh : (Plan.manuscript m hm N).2.History Smoothing.profile A δ) :
    x * (linkDirections hn A).gradientSq (physicalPin m hm N x) ≤
      128 * m * Real.exp (growth (m^2) *
      ∑ j ∈ Finset.range (Plan.manuscript m hm N).2.depth, δ j) * physicalPin m hm N x A := by
  rw [physicalPin, ← mul_div_assoc]
  exact physicalPin_partials m hm hn hx (fun _ hv vp => pinN_gradient m hm hn ha hp hh hv vp)

end KSVacuum
