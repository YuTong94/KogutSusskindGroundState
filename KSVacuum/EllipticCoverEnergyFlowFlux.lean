import KSVacuum.EllipticCoverEnergyFlowPlaquettes

/-!
# Time differentiation of a cover face and the four-edge bound
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

open scoped ENNReal
namespace Energy

namespace Flow

open PeriodicGrid Fin.CommRing
variable {r : ℕ} {g f g' f' : AxisMap k} {j : Index}
  {B c α R t : ℝ} {a : Fin 3} {x y τ u v : ℤ}
  {X Y : VectorField Energy.Lattice 2}
open PeriodicGrid.Forms
variable {S : Finset Point} {v : Energy.Lattice} {U : Coeff}
variable (g f : AxisMap k) (τ x y : ℤ) (X : Fields₂) (c t : ℝ)

def circulation (t : ℝ) :=
  line g f τ (x+1) y X c 1 t - line g f τ x y X c 1 t -
    (line g f τ x (y+1) X c 0 t - line g f τ x y X c 0 t)

theorem flux_deriv :
    HasDerivAt (flux g f τ x y X c) (circulation g f τ x y X c t) t := by
  have q := hasDerivAt_pi.mp (inside_deriv axes k c X t) 2
  let h := (reading g f true true x y τ (p := 2)).restrictScalars ℝ
  have r := h.hasFDerivAt.comp_hasDerivAt t q
  change HasDerivAt (flux g f τ x y X c)
    (reading g f true true x y τ (generator axes k c (inside axes k c t X) 2)) t at r
  rw [generator_mag,magnetic,map_sub,reading_x,reading_y] at r
  exact r

theorem flux_cont : Continuous (flux g f τ x y X c) :=
  continuous_iff_continuousAt.mpr fun t => (flux_deriv g f τ x y X c t).continuousAt

theorem circulation_cont : Continuous (circulation g f τ x y X c) :=
  ((line_cont ..).sub (line_cont ..)).sub ((line_cont ..).sub (line_cont ..))

def tight (i : Fin 3) := patchNorm g f (τ,x,y) (inside axes k c t X i)

theorem tight_nonneg (i : Fin 3) : 0 ≤ tight g f τ x y X c t i := sqrt_nonneg _

theorem circulation_bound (q : Testable g f) :
    ‖circulation g f τ x y X c t‖ ≤
      32 * tight g f τ x y X c t 0 + 32 * tight g f τ x y X c t 1 := by
  have l (i j : ℤ) (a : Fin 3) (hi : (i-x).natAbs ≤ 1) (hj : (j-y).natAbs ≤ 1) :
      ‖line g f τ i j X c a t‖ ≤ 16 * tight g f τ x y X c t a :=
    reading_bound g f τ i j _ _ _ x y hi hj q
  unfold circulation
  apply (norm_sub_le ..).trans
  apply (add_le_add (norm_sub_le ..) (norm_sub_le ..)).trans
  linarith only [l (x+1) y 1 (by omega) (by omega),l x y 1 (by omega) (by omega),
    l x (y+1) 0 (by omega) (by omega),l x y 0 (by omega) (by omega)]

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
