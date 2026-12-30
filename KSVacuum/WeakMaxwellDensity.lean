import KSVacuum.QuaternionHaar
import KSVacuum.AngularLog

/-!
# Finite-order quaternions suffice for closed matching assertions
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open NormedSpace

theorem twist_period {d : ℍ} (p : d.re = 0) (n : ‖d‖ = 1) :
    NormedSpace.exp ((2*π) • d) = 1 := by
  rw [Quaternion.exp_of_re_eq_zero _ (by simp [p]),
    norm_smul_of_nonneg (by positivity : 0 ≤ 2*π),n,mul_one,cos_two_pi,sin_two_pi]
  simp

theorem twist_rat {d : ℍ} (p : d.re = 0) (n : ‖d‖ = 1) (q : ℚ) :
    (unit _ (angular_exp_norm p (2*π*q)))^q.den = 1 := by
  let := NormedAlgebra.restrictScalars ℚ ℝ ℍ
  have e : (q.den:ℝ)*(2*π*q) = q.num*(2*π) := by
    have h : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    rw [Rat.cast_def]
    field_simp
  apply Subtype.ext
  change reprQ (_ ^ q.den) = reprQ 1
  rw [map_pow,map_one]
  change NormedSpace.exp ((2*π*q) • d) ^ q.den = 1
  rw [← NormedSpace.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,e,← smul_smul,
    Int.cast_smul_eq_zsmul,NormedSpace.exp_zsmul,twist_period p n,one_zpow]

theorem twist_dense {P : GroupQ → Prop} (closed : IsClosed {g | P g})
    (h : ∀ g : GroupQ, ∀ (q : ℕ) [NeZero q], g^q = 1 → P g) (Ω : GroupQ) : P Ω := by
  obtain ⟨a,p,_,e⟩ := exists_angular_log (repr_unit Ω)
  obtain ⟨d,r,n,f⟩ := im_direction a
  have ia : a.im = a := by simpa [p] using Quaternion.re_add_im a
  rw [ia] at f
  let F : ℝ → GroupQ := fun t => unit _ (angular_exp_norm r t)
  let := NormedAlgebra.restrictScalars ℚ ℝ ℍ
  have c : Continuous F :=
    (NormedSpace.exp_continuous.comp (continuous_id'.smul continuous_const)).subtype_mk _
  have y (x : ℝ) : P (F (2*π*x)) := by
    refine Rat.denseRange_cast.induction_on (p := fun v : ℝ => P (F (2*π*v))) x
      (closed.preimage (c.comp (continuous_const.mul continuous_id'))) ?_
    intro q
    let i : NeZero q.den := ⟨q.den_ne_zero⟩
    exact h _ q.den (twist_rat r n q)
  have z : F (2*π*((1/2*‖a‖)/(2*π))) = Ω := by
    apply Subtype.ext
    change NormedSpace.exp ((2*π*((1/2*‖a‖)/(2*π))) • d) = reprQ Ω
    rwa [mul_div_cancel₀ _ (show 2*π ≠ 0 by positivity),← smul_smul,f]
  rw [← z]
  exact y _

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
