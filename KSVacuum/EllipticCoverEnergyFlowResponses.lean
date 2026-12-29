import KSVacuum.EllipticCoverEnergyFlowKernel

/-!
# The full cover matrix from the actual minimizing impulse paths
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

open scoped ComplexOrder
structure Responses (g f : AxisMap k) (c : ℝ) where
  field : Index → Fields₂
  minimum : ∀ i, Pulse g f c i (field i)

variable (z : CompleteGrid g f c B α) (hc : 0 < c) (e : scale c ≤ B) (w : Rate B α)
    (D : Responses g f c) (v : Energy.Lattice)
include hc z in
theorem responses : Nonempty (Responses g f c) := by
  choose X h using z.attained hc
  exact ⟨⟨X,h⟩⟩

def Responses.curve (i : Index) (t : ℝ) := samples g f v c t (D.field i)

theorem Responses.cont (i : Index) : Continuous (D.curve v i) :=
  continuous_pi fun a => samples_cont _ _ _ _ _ a

def Responses.matrix := gram c (D.curve v)

include hc in
theorem Responses.psd : (D.matrix v).PosSemidef := gram_psd _ hc (D.cont v)

include z hc e w in
theorem Responses.decay (i : Index) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (a : Fin 3) :
    ‖D.curve v i t a‖ ≤ sitePrice B α * exp (-(α/2/2) * rootDist v i) :=
  (D.minimum i).samples v z hc e w ht a

include z hc e w in
theorem Responses.entry_bound (i j : Index) :
    ‖D.matrix v i j‖ ≤ densityCost B α *
      exp (-(α/2/2) * rootDist v i) * exp (-(α/2/2) * rootDist v j) := by
  refine (integralPair_bound hc e (D.decay z hc e w v i) (D.decay z hc e w v j)).trans_eq ?_
  unfold densityCost
  ring

def matrixCost (B α : ℝ) := densityCost B α * shell (α/2/2/2)^2

include z hc e w in
theorem Responses.localized : Localized v (α/2/2/2) (matrixCost B α) (D.matrix v) :=
  localize v (densityCost_nonneg w.positive α) (quarter_rate w).pos
    (D.entry_bound z hc e w v)

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
