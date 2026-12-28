import KSVacuum.PWEntries

/-!
# Haar-preserving rotations of each real and imaginary coordinate pair
-/

noncomputable section
open Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.PW
open Haar

set_option maxRecDepth 8000

open Real Quadrature.Hopf

def rotorQ (i : Fin 3) (x : ℝ) : ℍ :=
  ⟨cos x,if i = 0 then sin x else 0,if i = 1 then sin x else 0,if i = 2 then sin x else 0⟩

theorem rotor_unit (i : Fin 3) (x : ℝ) : ‖rotorQ i x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_components]
  fin_cases i <;> simp [rotorQ,cos_sq_add_sin_sq]

def rotor (i : Fin 3) (x : ℝ) := Haar.unit _ (rotor_unit i x)

@[fun_prop] theorem rotor_cont (i : Fin 3) : Continuous (rotor i) := by
  apply Continuous.subtype_mk
  unfold rotorQ
  apply continuous_four <;> (try split_ifs) <;> fun_prop

theorem rotor_zero (i : Fin 3) : rotor i 0 = 1 := by
  apply Subtype.ext
  change rotorQ i 0 = 1
  simp [rotorQ]

def twist (i : Fin 3) (x : ℝ) (q : GroupQ) := rotor i x * q * rotor i x
def axis (i : Fin 3) (q : GroupQ) := if i = 0 then b q else if i = 1 then c q else d q

@[fun_prop] theorem axis_cont (i : Fin 3) : Continuous (axis i) := by
  unfold axis
  split_ifs <;> fun_prop

theorem twist_formula (i : Fin 3) (x : ℝ) (q : GroupQ) :
    a (twist i x q) = cos (2*x)*a q - sin (2*x)*axis i q ∧
    axis i (twist i x q) = sin (2*x)*a q + cos (2*x)*axis i q := by
  have h : reprQ (twist i x q) = rotorQ i x * reprQ q * rotorQ i x := by
    rw [twist,map_mul,map_mul]
    rfl
  rw [Real.cos_two_mul',Real.sin_two_mul]
  simp only [axis,a,b,c,d,h]
  fin_cases i <;> simp [rotorQ] <;> constructor <;> ring

theorem stationary_axis (i j : Fin 3) (hij : i ≠ j) (x : ℝ) (q : GroupQ) :
    axis j (twist i x q) = axis j q := by
  have h : reprQ (twist i x q) = rotorQ i x * reprQ q * rotorQ i x := by
    rw [twist,map_mul,map_mul]
    rfl
  simp only [axis,b,c,d,h]
  have hr := cos_sq_add_sin_sq x
  fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) |
    (simp [rotorQ]; ring_nf; rw [show sin x ^ 2 = 1 - cos x ^ 2 by linarith only [hr]]; ring)

end KSVacuum.Physical.PW
