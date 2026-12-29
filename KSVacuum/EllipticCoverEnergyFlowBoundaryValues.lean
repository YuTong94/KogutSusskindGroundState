import KSVacuum.EllipticCoverEnergyFlowBounded

/-!
# Bounded boundary data by finite exhaustion on the cover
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
variable (z : CompleteGrid g f c B α) (hc : 0 < c) (e : scale c ≤ B) (w : Rate B α)
    (D : Responses g f c) (v : Energy.Lattice)
variable {F G : Coeff} {γ C : ℝ} {M : Matrix Index Index ℂ}
variable (τ x y : ℤ)

theorem Responses.coarse_limit (F : Coeff) (i : Index) :
    Tendsto (fun J => coarse g f (D.lift J F) i) atTop (𝓝 (F i)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ({i} : Finset Index)] with J p
  rw [D.read,trunc,ite_eq_left (show i ∈ J from p (mem_singleton_self _))]

theorem Responses.horizontal_limit (F : Coeff) :
    Tendsto (fun J => horizontal (coarse g f (D.lift J F)) τ x y)
      atTop (𝓝 (horizontal F τ x y)) :=
  ((D.coarse_limit F (τ,1,x+1,y)).sub (D.coarse_limit F (τ,1,x,y))).sub
    ((D.coarse_limit F (τ,0,x,y+1)).sub (D.coarse_limit F (τ,0,x,y)))

theorem Responses.vertical_limit (F : Coeff) (a : Fin 3) :
    Tendsto (fun J => vertical (coarse g f (D.lift J F)) a τ x y)
      atTop (𝓝 (vertical F a τ x y)) := by
  refine ((D.coarse_limit F (τ+1,a,x,y)).sub (D.coarse_limit F (τ,a,x,y))).sub ?_
  simp only [jump]
  split
  · exact (D.coarse_limit F _).sub (D.coarse_limit F _)
  exact (D.coarse_limit F _).sub (D.coarse_limit F _)

include hc z e w

theorem Responses.patch_limit (h : BoundedData F) :
    Tendsto (fun J => patchEnergy g f τ x y (D.lift J F) c) atTop
      (𝓝 (∑ u ∈ hood (τ,x,y), D.value (τ,u) F)) :=
  tendsto_finsetSum _ fun u _ => D.value_limit z hc e w (τ,u) h

theorem Responses.value_real (h : BoundedData F) :
    pairing (D.matrix v) F F = (D.value v F : ℂ) := by
  have l := pairing_limit ((D.localized z hc e w v).summable v (half_pos (quarter_rate w).pos) h h)
  refine tendsto_nhds_unique l ((D.value_limit z hc e w v h).ofReal.congr'
    (Eventually.of_forall fun J => ?_))
  dsimp only
  rw [D.contract_eq z hc v J J F F (D.achieves z hc J F) (D.achieves z hc J F),energyAt_eq]

theorem Responses.value_nonneg (h : BoundedData F) :
    0 ≤ D.value v F := by
  refine ge_of_tendsto (D.value_limit z hc e w v h) (Eventually.of_forall fun J => ?_)
  exact div_nonneg (intervalIntegral.integral_nonneg zero_le_one (fun t _ => by
    unfold powerAt localPower
    positivity)) (by norm_num)

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
