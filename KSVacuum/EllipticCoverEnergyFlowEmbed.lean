import KSVacuum.EllipticCoverEnergyFlowEstimates
import KSVacuum.EllipticCoverEnergyShift

/-!
# The absolutely summable evolution agrees with the Hilbert-space evolution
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
variable {r : ℕ} {g f : AxisMap r} {U : Coeff} {B c α R t : ℝ}
  {i₀ : Fin 3} {x y τ u v : ℤ} {a b₀ : Bool}

theorem fold_id (s : Signal Energy.Lattice 1) (z : Energy.Lattice) :
    fold (AddMonoidHom.id Energy.Lattice) s z = s z := by
  rw [← (fold_at (AddMonoidHom.id Energy.Lattice) s z).tsum_eq]
  simp

theorem embed_eq (a : Summable U) :
    descend (AddMonoidHom.id Energy.Lattice) (pack a) = embed a := by
  funext i
  exact lp.ext (funext fun z => fold_id _ z)

theorem embed_inside (k : ℕ) (hc : 0 < c) (t : ℝ) (a : Summable U)
    (i : Fin 3) (z : Energy.Lattice) :
    inside axes k c t (embed a) i z = inside axes k c t (pack a) i z := by
  have r : descend (AddMonoidHom.id Energy.Lattice) (inside axes k c t (pack a)) =
      inside axes k c t (embed a) := by
    rw [descend_inside _ _ _ _ hc,embed_eq]
    rfl
  rw [← r]
  exact fold_id _ z

theorem embed_scan (g f : AxisMap r) (k : ℕ) (hc : 0 < c) (t : ℝ) (p : Summable U)
    (i : Fin 3) (a b : Bool) (x y u v τ : ℤ) :
    scan g f a b x y u v τ (inside axes k c t (embed p) i) =
      scan g f a b x y u v τ (inside axes k c t (pack p) i) := by
  simp only [scan,embed_inside k hc t]

variable {G : Type} [AddCommGroup G] {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p < ∞)]
  {e : Frame G} {X Y : VectorField G p}

theorem same_inside (c t : ℝ) (w : EqualFaces e k X Y) :
    inside e k c t X = inside e k c t Y := by
  simp only [inside,initial,initialPlate,w.1,w.2.1,w.2.2]

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
