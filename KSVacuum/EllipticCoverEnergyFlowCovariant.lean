import KSVacuum.EllipticCoverEnergyFlowRepeat

/-!
# Period covariance of the cover matrix and its infinite quadratic pairing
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
variable {g f : AxisMap k} {M l T : ℕ} {j : Index} {c B α : ℝ}
    {X Y : Fields₂} {v : Energy.Lattice}
variable (h : g.Repeats m N) (q : f.Repeats l M) (T : ℕ) (d : Energy.Lattice)
    (z : CompleteGrid g f c B α) (hc : 0 < c) (D : Responses g f c)

include h q z hc
theorem Responses.shift_matrix (v : Energy.Lattice) (i j : Index) :
    D.matrix (v + stride T m l d) (Energy.offset (stride T m l d) i)
      (Energy.offset (stride T m l d) j) = D.matrix v i j := by
  simp only [Responses.matrix,gram,Matrix.of_apply,integralPair,density,
    D.shift_inner h q T d z hc]

theorem Responses.shift_pairing (v : Energy.Lattice) (F G : Coeff) :
    pairing (D.matrix (v + stride T m l d)) F G =
      pairing (D.matrix v) (F ∘ Energy.offset (stride T m l d)) (G ∘ Energy.offset (stride T m l d)) := by
  let e := indexShift (stride T m l d)
  rw [pairing,pairing,← (e.prodCongr e).tsum_eq]
  apply tsum_congr
  intro i
  change conj (F (Energy.offset (stride T m l d) i.1)) *
    (G (Energy.offset (stride T m l d) i.2) *
      D.matrix (v + stride T m l d) (Energy.offset (stride T m l d) i.1)
        (Energy.offset (stride T m l d) i.2)) = _
  rw [D.shift_matrix h q T d z hc]
  rfl

theorem Responses.shift_value (v : Energy.Lattice) (F : Coeff) :
    D.value (v + stride T m l d) F =
      D.value v (F ∘ Energy.offset (stride T m l d)) := by
  rw [Responses.value,Responses.value,D.shift_pairing h q T d z hc]

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
