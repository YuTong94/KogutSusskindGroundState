import KSVacuum.WeakMaxwellMatrixIso
import KSVacuum.ClippingEnergy

/-!
# The exact multiplication potential in fundamental SU(2) coordinates
-/

noncomputable section
open Filter MeasureTheory
namespace KSVacuum.Physical.FixedBox.Fundamental

open Haar UniformGap.MatrixModel

/-- On the full Haar space the potential acts by pointwise multiplication
by the plaquette energy and the smoothed winding penalty. -/
theorem matrix_multiplier_ae {m N : ℕ} [NeZero N] (hm : 1 < m) (x u : ℝ)
    (v : Hilbert N) :
    ∀ᵐ V ∂matrixLaw N, coordinates N (multiplier (NeZero.pos N) hm x u v) V =
      (((2*(N:ℝ)^2 * magneticSum V + u * pinMatrix hm V)/x : ℝ) : ℂ) * coordinates N v V := by
  have p := ((configurations_law N).symm (configurations N)).quasiMeasurePreserving.ae
    (multiplier_ae (NeZero.pos N) hm x u v)
  filter_upwards [coordinates_ae (multiplier (NeZero.pos N) hm x u v),
    coordinates_ae v,p] with V hw hv h
  rw [hw,hv]
  refine h.trans ?_
  have e : toSU ((configurations N).symm V) = V :=
    (configurations N).apply_symm_apply V
  have b := magnetic_toSU ((configurations N).symm V)
  have c := pin_toSU hm ((configurations N).symm V)
  rw [e] at b c
  rw [b,c]
  rfl

end KSVacuum.Physical.FixedBox.Fundamental
