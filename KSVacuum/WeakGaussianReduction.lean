import KSVacuum.WeakGaussianShear
import KSVacuum.GaussianStack

/-!
# One-step integration of a twisted Hessian with exact quotient Jacobian
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open CircleLog Matrix
variable {α M a b : ℝ} {X Y : Type} [MeasureSpace X] [MeasureSpace Y]

abbrev Variables (p : Layer α M a b) (k : ℕ) :=
  CircleLog.Space (Fin p.size) (k*p.cells) × Fin 3 → ℝ

def energy (p : Layer α M a b) (k : ℕ) (O : Rotation (Fin 3)) (y : Variables p k) :=
  (1/(2*p.spacing)) * (y ⬝ᵥ (spatial (k*p.cells) O p.H *ᵥ y))

/-- The change of variables on the tree section. The shift is the minimizing
free field at fixed output and may depend on the temporal closure. -/
structure Reduction (p : Layer α M a b) (k : ℕ) (O : Rotation (Fin 3))
    (E : X → ℝ) (Q : Y → ℝ) where
  split : X ≃ᵐ Y × Variables p k
  law : MeasurePreserving split volume (ENNReal.ofReal (p.jac^(k*p.cells)) • (volume.prod volume))
  shift : Y → Variables p k
  measurable : Measurable shift
  energy : ∀ x, E x = Q (split x).1 +
    Gaussian.energy p k O ((split x).2 - shift (split x).1)

def mass (E : X → ℝ) := ∫ x, exp (-E x)

theorem Reduction.integral [SFinite (volume : Measure Y)] {p : Layer α M a b} {k : ℕ}
    {O : Rotation (Fin 3)} {E : X → ℝ} {Q : Y → ℝ} (r : Reduction p k O E Q) :
    mass E = p.factor k O * mass Q := by
  let h : Variables p k → ℝ := fun z => exp (-(1/(2*p.spacing)) *
    (z ⬝ᵥ (spatial (k*p.cells) O p.H *ᵥ z)))
  have d (x : X) : exp (-E x) = exp (-Q (r.split x).1) *
      h ((r.split x).2 - r.shift (r.split x).1) := by
    rw [r.energy,neg_add,Real.exp_add,Gaussian.energy,← neg_mul]
  rw [mass,split_integral (pow_nonneg p.det.le _) r.split r.law r.shift r.measurable
    (fun x => exp (-E x)) (fun y => exp (-Q y)) h d, mul_comm (∫ y, exp (-Q y)), ← mul_assoc]
  rfl

end KSVacuum.Weak.Gaussian
