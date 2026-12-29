import KSVacuum.CoverKernelSemigroupElectric
import KSVacuum.CoverKernelSemigroupKick
import KSVacuum.MicroHeatDyadicBound

/-!
# Kernel factorization of the magnetic time step
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro.Evolution
open Haar Tensor

open Scalar
variable {N : ℕ} (hn : 0 < N) {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
  (V : Scalar N) (p : ∀ U, 0 ≤ V U) {v w : Hilbert N}

def halfField (a : ℝ) (V : Scalar N) := (2*a)⁻¹ • V

include ha p in
theorem half_nonneg (U : Config N) : 0 ≤ halfField a V U :=
  mul_nonneg (by positivity : 0 ≤ (2*a)⁻¹) (p U)

theorem half_weight (s : ℝ) (U : Config N) :
    weight (halfField a V) s U = exp (-(s/(2*a))*V U) := by
  change exp (-s * ((2*a)⁻¹ * V U)) = _
  congr 1
  ring

def advance : Hilbert N →ₗ[ℂ] Hilbert N :=
  operator (magnetic_continuous ha hs V.continuous)

theorem advance_apply (v : Hilbert N) :
    advance ha hs V v =
      kick (halfField a V) s (electric (mul_pos ha hs) (kick (halfField a V) s v)) := by
  let f := weight (halfField a V) s
  let k := Scalar.action f v
  apply Lp.ext
  filter_upwards [operator_value (magnetic_continuous ha hs V.continuous) v,
    Scalar.value f (electric (mul_pos ha hs) k),operator_value (free_continuous (mul_pos ha hs)) k]
    with U b c d
  change operator (magnetic_continuous ha hs V.continuous) v U = Scalar.action f (electric (mul_pos ha hs) k) U
  rw [b,c,show electric (mul_pos ha hs) k U = _ from d,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Scalar.value f v] with Y e
  change (magneticStep a s V U Y:ℂ) * v Y = (f U:ℂ) * ((freeDensity (a*s) U Y:ℂ) * Scalar.action f v Y)
  rw [e]
  simp only [f,half_weight,magneticStep,Complex.ofReal_mul,mul_assoc]

include hn p in
theorem advance_norm (v : Hilbert N) : ‖advance ha hs V v‖ ≤ ‖v‖ := by
  rw [advance_apply]
  have q := kick_norm (halfField a V) (half_nonneg ha V p) hs
  exact (q _).trans ((electric_norm hn (mul_pos ha hs) _).trans (q v))

end KSVacuum.Physical.PW.Micro.Evolution
