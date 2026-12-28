import KSVacuum.NeumannOperator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Derivatives of product cosine modes
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

namespace Box
variable (B : Box I) (w : I → ℝ)

/-- Only the endpoint sine condition is needed on the frequencies. -/
def Admissible : Prop := ∀ i, sin (w i * (B.hi i - B.lo i)) = 0

def phase (i : I) (n : ℕ) (x : ℝ) :=
  w i ^ n * cos (w i * (x-B.lo i) + n*(π/2))

theorem dphase (i : I) (n : ℕ) (x : ℝ) :
    HasDerivAt (B.phase w i n) (B.phase w i (n+1) x) x := by
  have d := (((((hasDerivAt_id' x).sub_const (B.lo i)).const_mul (w i)).add_const
    (n*(π/2))).cos).const_mul (w i ^ n)
  unfold phase
  rw [Nat.cast_add, Nat.cast_one, add_mul (n : ℝ), one_mul, ← add_assoc,
    cos_add_pi_div_two, pow_succ]
  convert d using 1
  ring

theorem phase_two (i : I) (x : ℝ) :
    B.phase w i 2 x = -(w i ^ 2) * B.phase w i 0 x := by
  simp only [phase, Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero, pow_zero, one_mul,
    show (2 : ℝ)*(π/2) = π by ring, cos_add_pi]
  ring

theorem phase_face (h : B.Admissible w) (i : I) (x : I → ℝ) (hx : B.face i x) :
    B.phase w i 1 (x i) = 0 := by
  rcases hx with hx | hx <;> simp [phase, hx, cos_add_pi_div_two, h i]

variable [Fintype I]

def mode (n : I → ℕ) : Fn I :=
  ⟨fun x => ∏ i, B.phase w i (n i) (x i), by unfold phase; fun_prop⟩

theorem mode_apply (n : I → ℕ) (x : I → ℝ) :
    B.mode w n x = ∏ i, B.phase w i (n i) (x i) := rfl

theorem mode_zero (x : I → ℝ) :
    B.mode w 0 x = ∏ i, cos (w i * (x i - B.lo i)) := by
  simp [mode_apply, phase]

theorem mode_face (h : B.Admissible w) (i : I) (n : I → ℕ) (hn : n i = 1) :
    B.Vanish i (B.mode w n) := by
  intro x hx
  rw [mode_apply]
  exact prod_eq_zero (mem_univ i) (by rw [hn]; exact B.phase_face w h i x hx)

variable [DecidableEq I]

def step (i : I) : I → ℕ := Pi.single i 1

omit [Fintype I] in
@[simp] theorem step_self (i : I) : step i i = 1 := by simp [step]

omit [Fintype I] in
theorem step_ne {i j : I} (h : j ≠ i) : step i j = 0 := Pi.single_eq_of_ne h _

theorem mode_update (n : I → ℕ) (i : I) (x : I → ℝ) (t : ℝ) :
    B.mode w n (Function.update x i t) =
      B.phase w i (n i) t * ∏ j ∈ univ.erase i, B.phase w j (n j) (x j) := by
  rw [mode_apply, ← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  refine congrArg (B.phase w i (n i) t * ·) ?_
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem dmode (n : I → ℕ) (i : I) : Slope i (B.mode w n) (B.mode w (n+step i)) := by
  intro x t
  simp only [mode_update, Pi.add_apply, step_self]
  have e : (∏ j ∈ univ.erase i, B.phase w j (n j + step i j) (x j)) =
      ∏ j ∈ univ.erase i, B.phase w j (n j) (x j) :=
    prod_congr rfl fun j hj => by rw [step_ne (mem_erase.mp hj).1, add_zero]
  rw [e]
  exact (B.dphase w i (n i) t).mul_const _

theorem mode_double (i : I) : B.mode w (step i + step i) = (-(w i ^ 2)) • B.mode w 0 := by
  ext x
  have e := B.mode_update w (step i + step i) i x (x i)
  have e' := B.mode_update w 0 i x (x i)
  simp only [Function.update_eq_self, Pi.add_apply, step_self, Pi.zero_apply] at e e'
  rw [smul_apply, smul_eq_mul, e, e', phase_two, mul_assoc]
  refine congrArg (fun z => -(w i ^ 2) * (B.phase w i 0 (x i) * z)) ?_
  exact prod_congr rfl fun j hj => by rw [step_ne (mem_erase.mp hj).1, add_zero]

end Box

end KSVacuum.Neumann
