import KSVacuum.PhysicalUniformMatrix

/-!
# Extending the fundamental matrix representation to nonunit quaternion averages
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Physical.FixedBox.Fundamental

open UniformGap.MatrixModel Haar
open scoped ComplexConjugate

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def first (q : ℍ) : ℂ := ⟨q.re,q.imI⟩

def second (q : ℍ) : ℂ := ⟨q.imJ,q.imK⟩

def coefficients (q : ℍ) : Mat :=
  !![first q, second q; -conj (second q), conj (first q)]

theorem coefficients_add (q p : ℍ) :
    coefficients (q+p) = coefficients q + coefficients p := by
  have a : first (q+p) = first q + first p := rfl
  have b : second (q+p) = second q + second p := rfl
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [coefficients,a,b]
  abel

theorem coefficients_scale (t : ℝ) (q : ℍ) :
    coefficients (t • q) = t • coefficients q := by
  have a : first (t • q) = t • first q := by apply Complex.ext <;> simp [first]
  have b : second (t • q) = t • second q := by apply Complex.ext <;> simp [second]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [coefficients,a,b]

def encode : ℍ →ₗ[ℝ] Mat where
  toFun := coefficients
  map_add' := coefficients_add
  map_smul' := coefficients_scale

theorem encode_unit (q : GroupQ) : encode (reprQ q) = mat q := rfl

theorem encode_one : encode 1 = (1 : Mat) := by
  change (representation 1).val = _
  rw [map_one]
  rfl

theorem encode_star (p : ℍ) : encode (star p) = star (encode p) := by
  have a : first (star p) = conj (first p) := by apply Complex.ext <;> simp [first]
  have b : second (star p) = -second p := by apply Complex.ext <;> simp [second]
  change coefficients (star p) = star (coefficients p)
  rw [Matrix.star_eq_conjTranspose]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [coefficients,a,b]

theorem encode_mul (p q : ℍ) : encode (p*q) = encode p * encode q := by
  have a : first (p*q) = first p * first q - second p * conj (second q) := by
    apply Complex.ext <;> simp [first,second] <;> ring
  have b : second (p*q) = first p * second q + second p * conj (first q) := by
    apply Complex.ext <;> simp [first,second] <;> ring
  change coefficients (p*q) = coefficients p * coefficients q
  unfold coefficients
  rw [a,b,Matrix.mul_fin_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem encode_trace (q : ℍ) : (encode q).trace = (fundTrace q : ℂ) := by
  change (coefficients q).trace = _
  rw [coefficients,Matrix.trace_fin_two_of,fundTrace]
  apply Complex.ext <;> simp [first,two_mul]

end KSVacuum.Physical.FixedBox.Fundamental
