import KSVacuum.PWRotation

/-!
# Integration by parts on one coordinate circle
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Real Quadrature.Hopf
open scoped unitInterval
variable {i : Fin 3} {f g : GroupQ → ℝ}

theorem twist_cont (i : Fin 3) : Continuous (Function.uncurry (fun q x => twist i x q)) :=
  (((rotor_cont i).comp continuous_snd).mul continuous_fst).mul
    ((rotor_cont i).comp continuous_snd)

theorem unchanged (i : Fin 3) (x : ℝ) (F : GroupQ → ℝ) :
    (∫ q, F (twist i x q) ∂probability) = ∫ q, F q ∂probability :=
  (integral_mul_left_eq_self (μ := probability) (fun q => F (q*rotor i x)) (rotor i x)).trans
    (integral_mul_right_eq_self _ _)

theorem by_parts (i : Fin 3) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ q x, HasDerivAt (fun y => f (twist i y q)) (g (twist i x q)) x) :
    (∫ q, g q ∂probability) = 0 := by
  have p (q : GroupQ) :
      (∫ x : I, g (twist i x q)) = f (twist i 1 q) - f q := by
    rw [unit_integral (fun x => g (twist i x q))]
    have k : Continuous (fun x => g (twist i x q)) :=
      hg.comp (((rotor_cont i).mul continuous_const).mul (rotor_cont i))
    have z : twist i 0 q = q := by rw [twist,rotor_zero,one_mul,mul_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h q x)
      (k.intervalIntegrable _ _),z]
  have k : Integrable (Function.uncurry (fun (q : GroupQ) (x : I) => g (twist i x q)))
      (probability.prod volume) :=
    by
      apply int_compact
      have r : Continuous (fun p : GroupQ × I => rotor i p.2) :=
        (rotor_cont i).comp (continuous_subtypeVal.comp continuous_snd)
      exact hg.comp ((r.mul continuous_fst).mul r)
  have e := integral_integral_swap k
  simp_rw [p,unchanged] at e
  have m : Continuous (fun q => f (twist i 1 q)) :=
    hf.comp ((continuous_const.mul continuous_id).mul continuous_const)
  rw [integral_sub (int_compact m) (int_compact hf),unchanged,sub_self,
    integral_const,probReal_univ,one_smul] at e
  exact e.symm

theorem twist_deriv (i : Fin 3) (q : GroupQ) (x : ℝ) :
    HasDerivAt (fun y => a (twist i y q)) (-2*axis i (twist i x q)) x ∧
    HasDerivAt (fun y => axis i (twist i y q)) (2*a (twist i x q)) x := by
  have h := fun y => twist_formula i y q
  simp only [(h _).1,(h _).2]
  have b : HasDerivAt (fun x : ℝ => 2*x) 2 x := by
    simpa using (hasDerivAt_id' x).const_mul 2
  constructor
  · convert (b.cos.mul_const (a q)).sub (b.sin.mul_const (axis i q)) using 1
    ring
  · convert (b.sin.mul_const (a q)).add (b.cos.mul_const (axis i q)) using 1
    ring

end KSVacuum.Physical.PW
