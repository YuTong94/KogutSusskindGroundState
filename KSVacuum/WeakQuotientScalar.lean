import KSVacuum.WeakQuotientSpatialDet
import KSVacuum.WeakQuotientOscillatorConstant

/-!
# Cancellation of the microscopic spatial and longitudinal determinants
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.Weak.Gaussian.Spatial

open Matrix
open scoped Quaternion

open Hodge Oscillator Initialization QuotientVolume
variable {N M : ℕ} (hn : 0 < N) (r : Plan N M)

def longitudinal (N : ℕ) := 3*(N^2-1)
def transverseCount (N : ℕ) := 3*(N^2+1)

theorem longitudinal_count : Fintype.card (GaugeSlot hn) = longitudinal N := by
  change Fintype.card (Coordinates.Time hn × Fin 3) = _
  rw [Fintype.card_prod,Coordinates.time_count,Fintype.card_fin,longitudinal,mul_comm]

include hn in
theorem transverse_count : Fintype.card (Index N) = transverseCount N := by
  rw [Fintype.card_congr (labels hn),← finrank_euclideanSpace (𝕜 := ℝ),dimension hn]
  rfl

private theorem root_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (√x)^n = x ^ ((n:ℝ)/2) := by
  rw [sqrt_eq_rpow,← rpow_mul_natCast hx,show (1:ℝ)/2*n = n/2 by ring]

theorem tree_jacobian {x : ℝ} (hx : 0 < x) :
    treeJacobian hn r x =
      √(basedLaplacian hn).det * (√x)^transverseCount N := by
  have d := (basedLaplacian_pos hn).det_pos
  have b := tree_squared hn r hx
  rw [transverse_count hn] at b
  apply (sq_eq_sq₀ (treeJacobian_pos hn r hx).le (by positivity)).mp
  rw [b,mul_pow,sq_sqrt d.le,pow_right_comm,sq_sqrt hx.le]

/-- The determinant of the based gradient has disappeared exactly,
before any logarithm or estimate is taken. -/
theorem determinant_cancel {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    treeJacobian hn r x * Weak.Gaussian.mass (gaugeEnergy hn a) =
      (2*π*a)^((longitudinal N:ℝ)/2) * x^((transverseCount N:ℝ)/2) := by
  have d := (sqrt_pos.mpr (basedLaplacian_pos hn).det_pos).ne'
  rw [tree_jacobian hn r hx,gaugeVolume hn ha,longitudinal_count,
    root_pow (by positivity : 0 ≤ 2*π*a),root_pow hx.le]
  field_simp

end KSVacuum.Weak.Gaussian.Spatial
