import KSVacuum.PWPhase

/-!
# Two spinor directions and the generating matrix entry
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

def scale (z : ℂ) := (Real.sqrt (1+‖z‖^2))⁻¹

theorem scale_pos (z : ℂ) : 0 < scale z := by unfold scale; positivity

theorem scale_sq (z : ℂ) : ‖(scale z:ℂ)‖^2 + ‖(scale z:ℂ)*z‖^2 = 1 := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (scale_pos z).le,scale,mul_pow,
    inv_pow,Real.sq_sqrt (by positivity)]
  field_simp

def left (z : ℂ) := matrixQ _ _ (scale_sq z)
def right (t : ℂ) := (left (conj t))⁻¹

theorem left_A (z : ℂ) : A (left z) = scale z := rfl
theorem left_B (z : ℂ) : B (left z) = (scale z:ℂ)*z := rfl
theorem right_A (t : ℂ) : A (right t) = scale t := by
  rw [right,A_inv,left_A,Complex.conj_ofReal,scale,scale,RCLike.norm_conj]
theorem right_B (t : ℂ) : B (right t) = -((scale t:ℂ)*conj t) := by
  rw [right,B_inv,left_B,scale,scale,RCLike.norm_conj]

theorem left_pair (w z : ℂ) :
    A (left w * (left z)⁻¹) = scale w * scale z * (1 + conj z*w) := by
  rw [A_mul,A_inv,B_inv,left_A,left_A,left_B,left_B,map_neg,map_mul,
    Complex.conj_ofReal]
  ring

theorem right_pair (t u : ℂ) :
    A ((right t)⁻¹ * right u) = scale t * scale u * (1 + conj t*u) := by
  rw [A_mul,A_inv,B_inv,right_A,right_A,right_B,right_B,map_neg,map_mul,
    Complex.conj_ofReal,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

def entry (z t : ℂ) (q : GroupQ) :=
  A q + (-conj (B q))*z + (B q + conj (A q)*z)*t

@[fun_prop] theorem continuous_entry (z t : ℂ) : Continuous (entry z t) := by
  unfold entry
  fun_prop

theorem generate (z t : ℂ) (q : GroupQ) :
    A (left z * (q * right t)) = scale z * scale t * entry z t q := by
  rw [A_mul,A_mul,B_mul,left_A,left_B,right_A,right_B]
  simp only [entry,map_add,map_mul,map_neg,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

end KSVacuum.Physical.PW
