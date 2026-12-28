import KSVacuum.NeumannCovariance

/-!
# The constants in §4.1 for density proportional to exp(−E/r)
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

open Cube.Matrix
variable {B : Box I} {P : Potential I} {w : I → ℝ} {c r t : ℝ}
  {f g : Fn I} {df dg : I → Fn I}

theorem Curved.smul (h : Curved B P w c) (ht : 0 ≤ t) :
    Curved B (P.scaled t) w (t*c) := by
  intro x hx y
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (h x hx y) ht).trans_eq
  simp only [act, Potential.hess, Potential.scaled, smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The conjugated lower bound suffices for arbitrary positive diagonal weights. -/
theorem weighted_covariance (hr : 0 < r) (hc : 0 < c)
    (h : ∀ x ∈ B.carrier, Lower (P.hess x) c)
    (k : ∀ x ∈ B.carrier, Lower (conjugate (P.hess x) w) (c/2))
    (d : ∀ i, Slope i f (df i)) (e : ∀ i, Slope i g (dg i)) :
    let M := B.avg (r⁻¹ • P.U)
    |M (f*g) - M f * M g| ≤ (2*r/c) *
      √(energy M (fun i => exp (w i)) df) * √(energy M (fun i => exp (-w i)) dg) := by
  intro M
  have hr' : 0 < r⁻¹ := inv_pos.mpr hr
  have a := covariance (mul_pos hr' hc) ((curved_one h).smul hr'.le)
    (mul_pos hr' (half_pos hc)) ((curved_exp k).smul hr'.le) (fun _ => (exp_pos _).ne') d e
  have v : (fun i => exp (-w i)) = (fun i => exp (w i))⁻¹ := by ext; simp [exp_neg]
  rw [v]
  apply a.trans_eq
  change √(energy M (fun i => exp (w i)) df) / (r⁻¹ * (c/2)) * _ = _
  congr 1
  field_simp

theorem variance (hr : 0 < r) (hc : 0 < c)
    (h : ∀ x ∈ B.carrier, Lower (P.hess x) c) (d : ∀ i, Slope i f (df i)) :
    let M := B.avg (r⁻¹ • P.U)
    M (f^2) - (M f)^2 ≤ r/c * ∑ i, M (df i ^ 2) := by
  intro M
  have hr' : 0 < r⁻¹ := inv_pos.mpr hr
  have k := (curved_one h).smul hr'.le
  have a := covariance (mul_pos hr' hc) k (mul_pos hr' hc) k (fun i => one_ne_zero) d d
  have z : 0 ≤ energy M 1 df := by
    unfold M
    rw [Box.avg_energy]
    exact div_nonneg (energy_nonneg ..) (B.partition_pos _).le
  rw [pow_two f, pow_two (M f)]
  rw [inv_one] at a
  apply (le_abs_self _).trans (a.trans_eq _)
  change √(energy M 1 df) / (r⁻¹*c) * √(energy M 1 df) = _
  rw [div_mul_eq_mul_div, ← pow_two, Real.sq_sqrt z]
  simp only [energy, Pi.one_apply, one_pow, one_mul]
  field_simp

omit [Fintype I] in
theorem slope_coord (i j : I) :
    Slope j (coord i) (if j = i then 1 else 0) := by
  by_cases h : j = i
  · subst j; rw [ite_eq_left rfl]; exact Slope.coordinate _
  rw [ite_eq_right h]
  apply Slope.independent
  intro x t
  exact Function.update_of_ne (Ne.symm h) _ _

theorem coordinate_variance (hr : 0 < r) (hc : 0 < c)
    (h : ∀ x ∈ B.carrier, Lower (P.hess x) c) (i : I) :
    let M := B.avg (r⁻¹ • P.U)
    M (coord i ^ 2) - (M (coord i))^2 ≤ r/c := by
  simpa [ite_pow, apply_ite, Box.avg_one] using variance hr hc h (slope_coord i)

end KSVacuum.Neumann
