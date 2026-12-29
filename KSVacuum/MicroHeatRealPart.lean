import KSVacuum.MicroHeatGreen

/-!
# Angular Hessian of the real quaternion coordinate
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Quadrature.Hopf

set_option maxRecDepth 8000

theorem turn_formula (i : Fin 3) (t : ℝ) (q : GroupQ) :
    a (turn i t q) = cos (t/2)*a q - sin (t/2)*axis i q ∧
    axis i (turn i t q) = sin (t/2)*a q + cos (t/2)*axis i q := by
  have h : reprQ (turn i t q) = rotorQ i (t/2) * reprQ q := by
    rw [turn,map_mul]
    rfl
  simp only [axis,a,b,c,d,h]
  fin_cases i <;> constructor <;> simp [rotorQ] <;> ring

theorem realPart_deriv (i : Fin 3) (q : GroupQ) (t : ℝ) :
    HasDerivAt (fun s => a (turn i s q)) (-axis i (turn i t q)/2) t ∧
    HasDerivAt (fun s => axis i (turn i s q)) (a (turn i t q)/2) t := by
  have h := fun s => turn_formula i s q
  simp only [(h _).1,(h _).2]
  have e : HasDerivAt (fun s : ℝ => s/2) (1/2) t := (hasDerivAt_id' _).div_const _
  constructor
  · convert (e.cos.mul_const (a q)).sub (e.sin.mul_const (axis i q)) using 1
    ring
  · convert (e.sin.mul_const (a q)).add (e.cos.mul_const (axis i q)) using 1
    ring

def realPart (p q : GroupQ) := a (q*p⁻¹)

def realSpeed (p : GroupQ) (i : Fin 3) (q : GroupQ) := -axis i (q*p⁻¹)/2

@[fun_prop] theorem realPart_continuous (p : GroupQ) : Continuous (realPart p) :=
  continuous_a.comp (continuous_id.mul continuous_const)

@[fun_prop] theorem realSpeed_continuous (p : GroupQ) (i : Fin 3) :
    Continuous (realSpeed p i) :=
  ((axis_cont i).comp (show Continuous (fun q : GroupQ => q*p⁻¹) from
    continuous_id.mul continuous_const)).neg.div_const 2

theorem turn_mul (i : Fin 3) (s : ℝ) (p q : GroupQ) :
    turn i s q * p = turn i s (q*p) := mul_assoc _ _ _

theorem realPart_first (p : GroupQ) (i : Fin 3) :
    HasAngular i (realPart p) (realSpeed p i) := by
  refine ⟨realPart_continuous p,realSpeed_continuous p i,fun q t => ?_⟩
  simp only [realPart,realSpeed,turn_mul]
  exact (realPart_deriv i _ _).1

theorem realPart_second (p : GroupQ) (i : Fin 3) :
    HasAngular i (realSpeed p i) (fun q => -realPart p q/4) := by
  refine ⟨realSpeed_continuous p i,(realPart_continuous p).neg.div_const 4,fun q t => ?_⟩
  simp only [realPart,realSpeed,turn_mul]
  convert ((realPart_deriv i (q*p⁻¹) t).2.neg.div_const 2) using 1
  ring

theorem realPart_speed (p q : GroupQ) :
    ∑ i, (realSpeed p i q)^2 = (1-(realPart p q)^2)/4 := by
  simp [Fin.sum_univ_three,realSpeed,axis,realPart]
  linarith [sum_sq (q*p⁻¹)]

end KSVacuum.Physical.PW.Micro
