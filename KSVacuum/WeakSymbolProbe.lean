import KSVacuum.TwistedPositive

/-!
# A single two-colour twist tests any real frequency on the paired time cover
-/

noncomputable section
open Finset Matrix Filter Topology Real
open scoped Classical ComplexConjugate
namespace KSVacuum.CircleLog.Probe
open Uneven.Slab

def matrix (z : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![z.re,-z.im,0; z.im,z.re,0; 0,0,1]

def triple (z : ℂ) : Fin 3 → ℝ := ![z.re,z.im,0]

theorem matrix_mul (z w : ℂ) : matrix z * matrix w = matrix (z*w) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

theorem matrix_one : matrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix]

theorem matrix_star (z : ℂ) : star (matrix z) = matrix (conj z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix]

theorem act (z w : ℂ) : matrix z *ᵥ triple w = triple (z*w) := by
  ext i
  fin_cases i <;> simp [matrix,triple,mulVec,dotProduct,Fin.sum_univ_three] <;> ring

theorem dot (z w : ℂ) : triple z ⬝ᵥ triple w = (conj z * w).re := by
  simp [triple,dotProduct,Fin.sum_univ_three]

theorem square (z : ℂ) : triple z ⬝ᵥ triple z = ‖z‖^2 := by
  rw [dot,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]

def rotate (t : ℝ) : Rotation (Fin 3) :=
  ⟨matrix (wave t),Matrix.mem_unitaryGroup_iff.mpr (by
    rw [matrix_star,matrix_mul,mul_comm,wave_unit,matrix_one])⟩

theorem powers (t : ℝ) (m : ℤ) : (rotate t ^ m).val = matrix (character m t) := by
  induction m using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    change (1 : Matrix (Fin 3) (Fin 3) ℝ) = _
    simp [character,wave,matrix_one]
  | succ n ih =>
    rw [_root_.zpow_add,_root_.zpow_one]
    change (rotate t ^ (n:ℤ)).val * matrix (wave t) = _
    rw [ih,matrix_mul,next_char]
  | pred n ih =>
    rw [_root_.zpow_sub,_root_.zpow_one]
    change (rotate t ^ (-(n:ℤ))).val * star (matrix (wave t)) = _
    rw [ih,matrix_star,matrix_mul,prev_char]

end KSVacuum.CircleLog.Probe
