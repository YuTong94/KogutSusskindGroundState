import KSVacuum.EllipticCoverEnergyFlowTiles

/-!
# Restriction of a curvature to one actual half-open cell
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
variable (g f : AxisMap k) (v : Energy.Lattice) (X Y : Fields₂)

abbrev Samples (g f : AxisMap k) (v : Energy.Lattice) :=
  EuclideanSpace ℂ ↥(offsets g f v)

def restrictCell : Signal Energy.Lattice 2 →L[ℂ] Samples g f v :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : ↥(offsets g f v) =>
      lp.evalCLM ℂ (fun _ : Energy.Lattice => ℂ) 2 (atOffset (corner g f v) i))

theorem restrictCell_at (F : Signal Energy.Lattice 2) (i : ↥(offsets g f v)) :
    restrictCell g f v F i = F (atOffset (corner g f v) i) := rfl

def samples (c t : ℝ) (X : Fields₂) (a : Fin 3) :=
  restrictCell g f v (inside axes k c t X a)

theorem samples_cont (c : ℝ) (a : Fin 3) :
    Continuous (fun t => samples g f v c t X a) :=
  (restrictCell g f v).continuous.comp ((continuous_apply a).comp (continuous_inside axes k c X))

theorem samples_norm (c t : ℝ) (a : Fin 3) :
    ‖samples g f v c t X a‖^2 =
      ∑ i ∈ offsets g f v, ‖inside axes k c t X a (atOffset (corner g f v) i)‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,← sum_attach (offsets g f v)]
  rfl

variable {g f X}

theorem Pulse.samples (z : CompleteGrid g f c B α) (hc : 0 < c) (e : scale c ≤ B) (w : Rate B α)
    (l : Pulse g f c j X) (ht : t ∈ Set.Icc (0:ℝ) 1) (a : Fin 3) :
    ‖samples g f v c t X a‖ ≤ sitePrice B α * exp (-(α/2/2) * rootDist v j) := by
  have p := sitePrice_nonneg w.positive α
  apply le_of_sq_le_sq _ (mul_nonneg p (exp_pos _).le)
  rw [samples_norm]
  refine (l.patch z hc e w _ (offsets_small g f v) ht a).trans
    (pow_le_pow_left₀ (mul_nonneg p (exp_pos _).le) ?_ 2)
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (corner_distance g f v j)
      (neg_nonpos.mpr (quarter_rate w).pos.le))) p

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
