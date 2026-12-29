import KSVacuum.CoverKernelSemigroupGenerator
import KSVacuum.CoverKernelSemigroupScale

/-!
# The exact Hamiltonian eigen-equation in the time scale of the spatial walk
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro.Evolution
open Haar Tensor

variable {N m : ℕ} [NeZero N] (hN : 2 ≤ N) (hm : 1 < m) {x : ℝ} (hx : 0 < x)

theorem full_level (k : ℕ) :
    let p := fullProblem hN hm hx (le_refl 0)
    IsLevel (x/N) (squareField N) (p.level k/N) (p.vector k).val := by
  intro p n i
  let v := (p.vector k).val
  have b := congrArg conj (kinetic_residual hN hm hx i k)
  rw [map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,inner_conj_symm,
    inner_conj_symm] at b
  change ((p.level k/x-PW.energy i/2:ℝ):ℂ) * coeff i v =
    (((x^2)⁻¹:ℝ):ℂ) * ⟪magneticOp p.pos (mode i),v⟫_ℂ at b
  have s : ⟪magneticOp p.pos (mode i),v⟫_ℂ = coeff i (magneticOp p.pos v) :=
    mag_symmetric p.pos _ _
  rw [s,squareField_action,coeff_scale] at b
  rw [coeff_sub,coeff_scale,coeff_scale]
  exact scale_equation (by positivity : (0:ℝ) < N) hx b

end KSVacuum.Physical.PW.Micro.Evolution
