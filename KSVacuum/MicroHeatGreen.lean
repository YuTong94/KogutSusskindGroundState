import KSVacuum.MicroHeatTurn

/-!
# Angular integration by parts for the scalar Haar measure
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Quadrature.Hopf
open scoped unitInterval
variable {i : Fin 3} {f g u v : GroupQ → ℝ}

theorem HasAngular.eq (hf : HasAngular i f g) : angularD i f = g := by
  funext q
  simpa only [angularD,turn_zero] using (hf.along q 0).deriv

theorem HasAngular.mul (hf : HasAngular i f g) (hu : HasAngular i u v) :
    HasAngular i (fun q => f q*u q) (fun q => g q*u q + f q*v q) :=
  ⟨hf.continuous.mul hu.continuous,
    (hf.regular.mul hu.continuous).add (hf.continuous.mul hu.regular),
    fun q t => (hf.along q t).mul (hu.along q t)⟩

theorem HasAngular.increment (hf : HasAngular i f g) (q : GroupQ) :
    (∫ t : I, g (turn i t q)) = f (turn i 1 q) - f q := by
  rw [unit_integral (fun t => g (turn i t q))]
  have b : Continuous (fun t : ℝ => t/2) := continuous_id.div_const 2
  have c : Continuous (fun t : ℝ => rotor i (t/2) * q) :=
    ((rotor_cont i).comp b).mul continuous_const
  have k : Continuous (fun t : ℝ => g (turn i t q)) := hf.regular.comp c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf.along q t)
    (k.intervalIntegrable _ _),turn_zero]

theorem HasAngular.turn_int (hf : HasAngular i f g) :
    Integrable (Function.uncurry (fun (q : GroupQ) (t : I) => g (turn i t q)))
      (probability.prod volume) := by
  have b : Continuous (fun y : GroupQ × I => (y.2:ℝ)/2) :=
    (continuous_subtypeVal.comp continuous_snd).div_const 2
  have c : Continuous (fun y : GroupQ × I => rotor i (y.2/2) * y.1) :=
    ((rotor_cont i).comp b).mul continuous_fst
  apply int_compact
  exact hf.regular.comp c

theorem HasAngular.zero (hf : HasAngular i f g) : (∫ q, g q ∂probability) = 0 := by
  have inv (t : ℝ) (a : GroupQ → ℝ) :
      (∫ q, a (turn i t q) ∂probability) = ∫ q, a q ∂probability :=
    integral_mul_left_eq_self (μ := probability) a (rotor i (t/2))
  have e := integral_integral_swap hf.turn_int
  simp_rw [hf.increment,inv] at e
  have m : Continuous (fun q => f (turn i 1 q)) :=
    hf.continuous.comp (show Continuous (fun q => rotor i (1/2)*q) from
      continuous_const.mul continuous_id)
  rw [integral_sub (int_compact m) (int_compact hf.continuous),inv,sub_self,
    integral_const,probReal_univ,one_smul] at e
  exact e.symm

theorem HasAngular.skew (hf : HasAngular i f g) (hu : HasAngular i u v) :
    (∫ q, g q*u q ∂probability) = -∫ q, f q*v q ∂probability := by
  have h := (hf.mul hu).zero
  have a : Integrable (fun q => g q*u q) probability := int_compact (hf.regular.mul hu.continuous)
  have b : Integrable (fun q => f q*v q) probability := int_compact (hf.continuous.mul hu.regular)
  rw [integral_add a b] at h
  exact eq_neg_of_add_eq_zero_left h

theorem LinkSmooth.continuous (h : LinkSmooth f) : Continuous f := (h.first 0).continuous

theorem LinkSmooth.lap (h : LinkSmooth f) : Continuous (lapOne f) :=
  continuous_finsetSum _ fun i _ => (h.second i).regular

theorem LinkSmooth.green (hf : LinkSmooth f) (hu : LinkSmooth u) :
    (∫ q, lapOne f q*u q ∂probability) = ∫ q, f q*lapOne u q ∂probability := by
  simp only [lapOne,sum_mul,mul_sum]
  have a (i) : Integrable (fun q => angularD i (angularD i f) q * u q) probability :=
    int_compact ((hf.second i).regular.mul hu.continuous)
  have b (i) : Integrable (fun q => f q * angularD i (angularD i u) q) probability :=
    int_compact (hf.continuous.mul (hu.second i).regular)
  rw [integral_finsetSum _ (fun i _ => a i),integral_finsetSum _ (fun i _ => b i)]
  refine sum_congr rfl fun i _ => ?_
  rw [(hf.second i).skew (hu.first i),(hf.first i).skew (hu.second i),neg_neg]

end KSVacuum.Physical.PW.Micro
