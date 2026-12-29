import KSVacuum.MicroHeatCharacter
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# A continuous one-link spectral kernel at all positive times
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

def damping (t : ℝ) (n : ℕ) := exp (-t * (Test.weight n / 2))

def radialTerm (t θ : ℝ) (n : ℕ) := damping t n * ((n:ℝ)+1) * angular θ n

def radialKernel (t θ : ℝ) := ∑' n, radialTerm t θ n

/-- Heat time is measured for the generator Δ/2. -/
def oneLink (t : ℝ) (p q : GroupQ) := radialKernel t (classAngle (p*q⁻¹))

def envelope (t : ℝ) (n : ℕ) := ((n:ℝ)+1)^2 * exp (-(t/8)*n)

theorem envelope_summable {t : ℝ} (ht : 0 < t) : Summable (envelope t) := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_pow_mul_exp_neg_nat_mul 2 (by positivity : 0 < t/8))
  refine (h.mul_right (exp (t/8))).congr fun n => ?_
  rw [envelope,mul_assoc,← exp_add,Nat.cast_add,Nat.cast_one]
  congr 2
  ring

theorem damping_bound {t u : ℝ} (ht : 0 ≤ t) (e : t ≤ u) (n : ℕ) :
    damping u n ≤ exp (-(t/8)*n) := by
  apply exp_le_exp.mpr
  unfold Test.weight
  have y : (n:ℝ) ≤ n*((n:ℝ)+2) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  linarith only [mul_le_mul e y (Nat.cast_nonneg n) (ht.trans e)]

theorem radialTerm_bound {t u : ℝ} (ht : 0 ≤ t) (e : t ≤ u) (θ : ℝ) (n : ℕ) :
    ‖radialTerm u θ n‖ ≤ envelope t n := by
  have d : 0 < damping u n := exp_pos _
  rw [radialTerm,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < damping u n * (n+1:ℝ))]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (damping_bound ht e n)
    (by positivity : 0 ≤ (n+1:ℝ))) (angular_bound θ n) (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold envelope
  ring

theorem radialTerm_summable {t : ℝ} (ht : 0 < t) (θ : ℝ) : Summable (radialTerm t θ) :=
  Summable.of_norm_bounded (envelope_summable ht) (radialTerm_bound ht.le le_rfl θ)

theorem radialKernel_continuous {t : ℝ} (ht : 0 < t) : Continuous (radialKernel t) :=
  continuous_tsum (f := fun n θ => radialTerm t θ n)
    (fun n => by unfold radialTerm; fun_prop) (envelope_summable ht)
    (fun n θ => radialTerm_bound ht.le le_rfl θ n)

theorem oneLink_spectral (t : ℝ) (p q : GroupQ) :
    oneLink t p q = ∑' n, damping t n * (shell n p q).re := by
  unfold oneLink radialKernel
  exact tsum_congr fun n => by rw [radialTerm,shell_angular,mul_assoc]

theorem oneLink_twenty (p q : GroupQ) : oneLink 20 p q = freeLink p q :=
  oneLink_spectral 20 p q

theorem oneLink_symmetric (t : ℝ) (p q : GroupQ) : oneLink t p q = oneLink t q p := by
  rw [oneLink_spectral,oneLink_spectral]
  exact tsum_congr fun n => by rw [← shell_flip n p q,Complex.conj_re]

theorem oneLink_continuous {t : ℝ} (ht : 0 < t) :
    Continuous (Function.uncurry (oneLink t)) :=
  (radialKernel_continuous ht).comp (classAngle_continuous.comp
    (show Continuous (fun q : GroupQ × GroupQ => q.1*q.2⁻¹) by fun_prop))

end KSVacuum.Physical.PW.Micro
