import KSVacuum.NeumannInterpolation
import KSVacuum.DensityRatio

/-!
# Response of a local observable to a change in potential
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

open Cube.Matrix
variable {B : Box I} {P Q : Potential I} {w : I → ℝ} {c r F L : ℝ}

omit [DecidableEq I] in
theorem Box.energy_le (U : Fn I) (w : I → ℝ) (f : I → Fn I) (hf : 0 ≤ F)
    (h : ∀ x ∈ B.carrier, (∑ i, w i^2 * f i x ^ 2) ≤ F^2) :
    √(energy (B.avg U) w f) ≤ F := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨hf, ?_⟩
  have e : energy (B.avg U) w f = B.avg U (∑ i, w i^2 • (f i ^ 2)) := by
    simp only [energy, map_sum, map_smul, smul_eq_mul]
  rw [e]
  apply B.avg_le
  intro x hx
  simpa only [sum_apply, smul_apply, smul_eq_mul, pow_apply] using h x hx

def Stable (B : Box I) (P : Potential I) (w : I → ℝ) (c : ℝ) :=
  (∀ x ∈ B.carrier, Lower (P.hess x) c) ∧
  (∀ x ∈ B.carrier, Lower (conjugate (P.hess x) w) (c/2))

theorem Stable.mix (h : Stable B P w c) (k : Stable B Q w c)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Stable B (P.mix Q t) w c := by
  refine ⟨fun x hx => ?_, fun x hx => lower_mix_weighted ht (h.2 x hx) (k.2 x hx)⟩
  exact lower_mix ht (h.1 x hx) (k.1 x hx)

theorem response (hr : 0 < r) (hc : 0 < c)
    (h : Stable B P w c) (k : Stable B Q w c)
    {f : Fn I} {df : I → Fn I} (d : ∀ i, Slope i f (df i))
    (hf : 0 ≤ F) (hl : 0 ≤ L)
    (a : ∀ x ∈ B.carrier, ∑ i, exp (w i)^2 * df i x ^ 2 ≤ F^2)
    (b : ∀ x ∈ B.carrier, ∑ i, exp (-w i)^2 * (Q.A i x - P.A i x)^2 ≤ L^2) :
    |B.avg (r⁻¹ • Q.U) f - B.avg (r⁻¹ • P.U) f| ≤ 2/c * F * L := by
  have z : ∀ i, Slope i (Q.U-P.U) (Q.A i-P.A i) := fun i => (Q.dU i).sub (P.dU i)
  have e := Cube.segment (f := fun t => B.avg (r⁻¹ • (P.mix Q t).U) f) (D := 2/c * F * L)
    (fun t _ => mean_derivative B P Q r f t) (by
      intro t ht
      have j := h.mix k ht
      have u := weighted_covariance hr hc j.1 j.2 d z
      let U := r⁻¹ • (P.mix Q t).U
      have v := Box.energy_le U (fun i => exp (w i)) df hf a
      have q := Box.energy_le (B := B) U (fun i => exp (-w i)) (fun i => Q.A i-P.A i) hl b
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hr)]
      apply (mul_le_mul_of_nonneg_left u (inv_pos.mpr hr).le).trans
      calc
        _ ≤ r⁻¹ * (2*r/c * F * L) := by gcongr
        _ = _ := by field_simp)
  simpa [Potential.mix] using e

end KSVacuum.Neumann
