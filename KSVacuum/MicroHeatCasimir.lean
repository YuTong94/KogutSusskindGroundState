import KSVacuum.MicroHeatRealPart
import KSVacuum.MicroHeatChebyshev

/-!
# Casimir formula for every shell on the radius-two group
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Polynomial Polynomial.Chebyshev

variable {i : Fin 3} {f g : GroupQ → ℝ}

theorem HasAngular.const_mul (h : HasAngular i f g) (c : ℝ) :
    HasAngular i (fun q => c*f q) (fun q => c*g q) :=
  ⟨continuous_const.mul h.continuous,continuous_const.mul h.regular,
    fun q t => (h.along q t).const_mul c⟩

theorem HasAngular.poly (h : HasAngular i f g) (P : ℝ[X]) :
    HasAngular i (fun q => P.eval (f q)) (fun q => P.derivative.eval (f q)*g q) :=
  ⟨P.continuous.comp h.continuous,(P.derivative.continuous.comp h.continuous).mul h.regular,
    fun q t => (P.hasDerivAt _).comp t (h.along q t)⟩

theorem LinkSmooth.of_derivatives {u v : Fin 3 → GroupQ → ℝ}
    (h : ∀ i, HasAngular i f (u i)) (k : ∀ i, HasAngular i (u i) (v i)) :
    LinkSmooth f ∧ lapOne f = fun q => ∑ i, v i q := by
  have e (i) : angularD i f = u i := (h i).eq
  have d (i) : angularD i (u i) = v i := (k i).eq
  constructor
  · constructor
    · intro i
      rw [e]
      exact h i
    intro i
    rw [e,d]
    exact k i
  funext q
  simp only [lapOne,e,d]

theorem polynomial_lap (p : GroupQ) (c : ℝ) (P : ℝ[X]) :
    LinkSmooth (fun q => c*P.eval (realPart p q)) ∧
      lapOne (fun q => c*P.eval (realPart p q)) = fun q =>
        c/4*((1-realPart p q^2)*P.derivative.derivative.eval (realPart p q) -
          3*realPart p q*P.derivative.eval (realPart p q)) := by
  obtain ⟨a,b⟩ := LinkSmooth.of_derivatives
    (fun i => ((realPart_first p i).poly P).const_mul c)
    (fun i => (((realPart_first p i).poly P.derivative).mul
      (realPart_second p i)).const_mul c)
  refine ⟨a,b.trans ?_⟩
  funext q
  simp_rw [mul_assoc (P.derivative.derivative.eval _),← sq]
  rw [← mul_sum,sum_add_distrib,← mul_sum,realPart_speed,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  norm_num
  ring

theorem shell_casimir (n : ℕ) (p : GroupQ) :
    LinkSmooth (fun q => (shell n p q).re) ∧
      lapOne (fun q => (shell n p q).re) = fun q => -Test.weight n * (shell n p q).re := by
  simp_rw [shell_polynomial]
  obtain ⟨a,b⟩ := polynomial_lap p (n+1) (U ℝ n)
  refine ⟨a,b.trans ?_⟩
  funext q
  rw [radial_equation]
  unfold realPart
  ring

end KSVacuum.Physical.PW.Micro
