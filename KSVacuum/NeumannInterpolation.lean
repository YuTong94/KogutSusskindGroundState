import KSVacuum.NeumannParametric

/-!
# Covariance along a linear interpolation of two potentials
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I] [Fintype I]

open Cube.Matrix

def Potential.mix (P Q : Potential I) (t : ℝ) : Potential I where
  U := P.U + t • (Q.U-P.U)
  A i := P.A i + t • (Q.A i-P.A i)
  H i j := P.H i j + t • (Q.H i j - P.H i j)
  dU i := (P.dU i).add (((Q.dU i).sub (P.dU i)).smul t)
  dA i j := (P.dA i j).add (((Q.dA i j).sub (P.dA i j)).smul t)

omit [DecidableEq I] in
theorem lower_mix {H K : I → I → ℝ} {t c : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (h : Lower H c) (k : Lower K c) :
    Lower (fun i j => H i j + t * (K i j - H i j)) c := by
  intro y
  have e (i : I) : act (fun i j => H i j + t * (K i j - H i j)) y i =
      act H y i + t * (act K y i - act H y i) := by
    simp only [act, add_mul, mul_assoc, sub_mul, mul_sub, sum_add_distrib,
      sum_sub_distrib, mul_sum]
  simp_rw [e]
  simp only [mul_add, sum_add_distrib, mul_left_comm (y _) t, mul_sub, sum_sub_distrib,
    ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (h y) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (k y) ht.1]

variable {P Q : Potential I} {w x : I → ℝ} {c r t : ℝ}

theorem lower_mix_weighted (ht : t ∈ Icc (0:ℝ) 1)
    (h : Lower (conjugate (P.hess x) w) c) (k : Lower (conjugate (Q.hess x) w) c) :
    Lower (conjugate ((P.mix Q t).hess x) w) c := by
  have e : conjugate ((P.mix Q t).hess x) w = fun i j =>
      conjugate (P.hess x) w i j + t * (conjugate (Q.hess x) w i j - conjugate (P.hess x) w i j) := by
    ext i j
    simp [conjugate, Potential.hess, Potential.mix]
    ring
  rw [e]
  exact lower_mix ht h k

omit [Fintype I] in
theorem variation_mix (P Q : Potential I) (r : ℝ) :
    Variation (fun t => r⁻¹ • (P.mix Q t).U) (fun _ => r⁻¹ • (Q.U-P.U)) := by
  constructor
  · simp only [Potential.mix, add_apply, smul_apply, smul_eq_mul, sub_apply]
    fun_prop
  · simp only [smul_apply, smul_eq_mul, sub_apply]
    fun_prop
  · intro t x
    have e := (((hasDerivAt_id' t).mul_const ((Q.U-P.U) x)).const_add (P.U x)).const_mul r⁻¹
    rw [one_mul] at e
    exact e

theorem mean_derivative (B : Box I) (P Q : Potential I) (r : ℝ) (f : Fn I) (t : ℝ) :
    let M := B.avg (r⁻¹ • (P.mix Q t).U)
    HasDerivAt (fun s => B.avg (r⁻¹ • (P.mix Q s).U) f)
      (-r⁻¹ * (M (f*(Q.U-P.U)) - M f * M (Q.U-P.U))) t := by
  intro M
  convert (variation_mix P Q r).mean B f t using 1
  rw [mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  unfold M
  ring

end KSVacuum.Neumann
