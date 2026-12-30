import KSVacuum.WeakQuotientScalar

/-!
# The explicit microscopic scalar in the fixed-closure identity
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.Weak.Gaussian.Spatial

open Matrix
open scoped Quaternion

open Hodge Oscillator Initialization QuotientVolume
variable {N M : ℕ} (hn : 0 < N) (r : Plan N M)

/-- The microscopic constant cₐ in the paper. The integration step in
physical units is c·(x/N) and its oscillator parameter is c/N. -/
def cellConstant (x c : ℝ) :=
  (2*π*(c*(x/N)))^((longitudinal N:ℝ)/2) * x^((transverseCount N:ℝ)/2) /
    oscillatorConstant hn r (c/N)

theorem density_closed {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    densityRatio hn r x (c/N) (c*(x/N)) = (cellConstant hn r x c)⁻¹ := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hn
  rw [densityRatio,cellConstant,inv_div,
    determinant_cancel hn r hx (by positivity),oscillator_constant hn r (by positivity)]

theorem cell_positive {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    0 < cellConstant hn r x c := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hn
  exact inv_pos.mp ((density_closed hn r hx hc) ▸
    densityRatio_pos hn r hx (by positivity : 0 < c/N) (by positivity : 0 < c*(x/N)))

/-- M_* = −ℓ K log cₐ. Both ℓ and K refer to the base clock. -/
def microscopicSlope (x c : ℝ) (l K : ℕ) :=
  -((l:ℝ)*K) * Real.log (cellConstant hn r x c)

theorem microLog_closed {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (l K : ℕ) :
    microLog hn r x (c/N) (c*(x/N)) l K = microscopicSlope hn r x c l K := by
  rw [microLog,microscopicSlope,density_closed hn r hx hc,Real.log_inv,mul_neg,neg_mul]

end KSVacuum.Weak.Gaussian.Spatial
