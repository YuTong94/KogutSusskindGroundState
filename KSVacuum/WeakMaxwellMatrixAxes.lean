import KSVacuum.WeakMaxwellMatrixFlow
import KSVacuum.LinkSpin
import Mathlib.Analysis.Matrix.Normed

/-!
# The radius-two electric translations as explicit Pauli matrix exponentials
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Physical.FixedBox.Fundamental

open UniformGap.MatrixModel Haar
open scoped ComplexConjugate InnerProductSpace
variable {N m : ℕ}

/-- Imaginary Pauli matrices ordered to agree with quaternion axes
I, J and K. The normalized infinitesimal generators are half these. -/
def axes (k : Fin 3) : Mat := ![
  !![Complex.I, 0; 0, -Complex.I],
  !![0, 1; -1, 0],
  !![0, Complex.I; Complex.I, 0]] k

def matrixHom : ℍ →+* Mat where
  toFun := encode
  map_one' := encode_one
  map_mul' := encode_mul
  map_zero' := map_zero encode
  map_add' := map_add encode

theorem encode_exp (q : ℍ) :
    encode (NormedSpace.exp q) = NormedSpace.exp (encode q) := by
  let _ : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  open scoped Matrix.Norms.Operator in
    exact NormedSpace.map_exp matrixHom encode.continuous_of_finiteDimensional q

variable [NeZero N]

theorem axis_eq (i : Generator N) :
    encode (axisOf (NeZero.pos N) i) = axes i.2.2 := by
  obtain ⟨a,v,k⟩ := i
  change coefficients _ = axes k
  apply Matrix.ext
  intro r s
  fin_cases k <;> fin_cases r <;> fin_cases s <;>
    apply Complex.ext <;> simp [coefficients,first,second,axes,axisOf,angularField,
      edgeOf,liftSite,residue_nat]

theorem rotate_matrix (i : Generator N) (t : ℝ) (V : ConfigSU N) (e : Haar.Edge N) :
    (rotate i t V e).val =
      if edgeOf i = e then NormedSpace.exp ((t/2) • axes i.2.2) * (V e).val
      else (V e).val := by
  change encode (reprQ (rotation (NeZero.pos N) i t e)) * (V e).val = _
  split
  · rename_i h
    subst e
    change encode (NormedSpace.exp (t • ((1/2:ℝ) • axisOf (NeZero.pos N) i))) * _ = _
    rw [encode_exp,map_smul,map_smul,axis_eq,smul_smul,← div_eq_mul_one_div]
  · rename_i h
    rw [rotate_inactive _ _ _ h,encode_one,one_mul]

theorem rotate_trig (i : Generator N) (t : ℝ) (V : ConfigSU N) :
    (rotate i t V (edgeOf i)).val =
      (Real.cos (t/2) • (1:Mat) + Real.sin (t/2) • axes i.2.2) * (V (edgeOf i)).val := by
  change encode (reprQ (rotation (NeZero.pos N) i t (edgeOf i))) * (V (edgeOf i)).val = _
  rw [rotate_active,map_add,map_smul,map_smul,encode_one,axis_eq]

end KSVacuum.Physical.FixedBox.Fundamental
