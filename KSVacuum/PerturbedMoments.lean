import KSVacuum.CoordinateMoment

/-!
# Moments with a real interpolation parameter
-/

noncomputable section
open Finset Real MeasureTheory
namespace KSVacuum.Perturbed

variable {I : Type} [Fintype I] [DecidableEq I]
variable {z L R a : ℝ} {V : (I → ℝ) → ℝ} {x : I → ℝ} {s : Finset I} {i : I}
variable {S T : Set (I → ℝ)}

variable {P : (I → ℝ) → ℝ} {B D : ℝ}

def evaluated (z : ℝ) (V P : (I → ℝ) → ℝ) (t : ℝ) (x : I → ℝ) :=
  P x * weight z (fun y => t * V y) x

def moment (z : ℝ) (V P : (I → ℝ) → ℝ) (t : ℝ) :=
  ∫ x, evaluated z V P t x

def mass (z : ℝ) (V : (I → ℝ) → ℝ) := moment z V (fun _ => 1)

def average (z : ℝ) (V : (I → ℝ) → ℝ) (t : ℝ) := moment z V V t / mass z V t

omit [DecidableEq I] in
theorem mass_eq (z : ℝ) (V : (I → ℝ) → ℝ) (t : ℝ) :
    mass z V t = ∫ x, weight z (fun y => t * V y) x := by
  simp [mass,moment,evaluated]

omit [DecidableEq I] in
theorem evaluation (e : ∀ x, |V x| ≤ B) (p : ∀ x, |P x| ≤ D)
    (z t u : ℝ) (b : |t| ≤ u) (x : I → ℝ) :
    ‖evaluated z V P t x‖ ≤ D*exp (u*B) * weight z (fun _ => 0) x := by
  have nn := (abs_nonneg _).trans (p x)
  have q : -(t*V x) ≤ u*B := (neg_le_abs _).trans ((abs_mul _ _).trans_le
    (mul_le_mul b (e x) (abs_nonneg _) ((abs_nonneg _).trans b)))
  rw [evaluated,Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos ..),mul_assoc]
  apply mul_le_mul (p _) _ (weight_pos ..).le nn
  rw [weight,weight,← exp_add,exp_le_exp]
  linarith

theorem zeroPotential (I : Type) [DecidableEq I] :
    Potential (I:=I) 0 (fun _ => 0) :=
  ⟨le_rfl,continuous_const,⟨0,fun _ => le_rfl⟩,by simp⟩

omit [DecidableEq I] in
theorem evaluated_continuous (c : Continuous V) (d : Continuous P) (z t : ℝ) :
    Continuous (evaluated z V P t) := by
  unfold evaluated weight
  fun_prop

omit [DecidableEq I] in
theorem evaluated_integrable (c : Continuous V) (d : Continuous P)
    (e : ∀ x, |V x| ≤ B) (p : ∀ x, |P x| ≤ D) (hz : 0 < z) (t : ℝ) :
    Integrable (evaluated z V P t) := by
  classical
  exact (((zeroPotential I).integrable hz).const_mul _).mono'
    (evaluated_continuous c d z t).aestronglyMeasurable
    (ae_of_all _ (evaluation e p z t |t| le_rfl))

end KSVacuum.Perturbed
