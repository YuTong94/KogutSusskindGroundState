import KSVacuum.EllipticCoverEnergyFlowModerate

/-!
# Gradient cancellation in both arguments of an infinite cell pairing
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

variable {F G H : Coeff} {γ C : ℝ} {M : Matrix Index Index ℂ}
  {v : Energy.Lattice} {W V : Energy.Lattice → ℂ}

def Annihilates (M : Matrix Index Index ℂ) (F : Coeff) :=
  ∀ i, HasSum (fun j => F j * M i j) 0

theorem right_zero (s : Summable (term M F G)) (a : Annihilates M G) :
    pairing M F G = 0 := by
  rw [pairing,s.tsum_prod]
  have q (i : Index) : ∑' j, term M F G (i,j) = 0 := by
    simpa only [term,mul_zero] using ((a i).mul_left (conj (F i))).tsum_eq
  simp only [q,tsum_zero]

theorem left_zero (s : Summable (term M F G)) (a : Annihilates M F) (h : M.IsHermitian) :
    pairing M F G = 0 := by
  rw [pairing,← (Equiv.prodComm Index Index).tsum_eq]
  change (∑' z : Index × Index, term M F G z.swap) = _
  rw [s.prod_symm.tsum_prod]
  have q (i : Index) : ∑' j, term M F G (j,i) = 0 := by
    have e : HasSum (fun j => star (F j * M i j)) 0 := by
      simpa only [star_zero] using (a i).star
    have u := (e.mul_left (G i)).tsum_eq
    rw [mul_zero] at u
    refine Eq.trans (tsum_congr (fun j => ?_)) u
    rw [term,star_mul,h.apply]
    change star (F j) * (G i * M j i) = _
    ring
  simp only [Prod.swap_prod_mk,q,tsum_zero]

theorem pairing_sub_right (s : Summable (term M F G)) (t : Summable (term M F H)) :
    pairing M F (G-H) = pairing M F G - pairing M F H := by
  rw [pairing,pairing,pairing,← s.tsum_sub t]
  exact tsum_congr fun z => by simp [term,sub_mul,mul_sub]

theorem pairing_sub_left (s : Summable (term M F H)) (t : Summable (term M G H)) :
    pairing M (F-G) H = pairing M F H - pairing M G H := by
  rw [pairing,pairing,pairing,← s.tsum_sub t]
  exact tsum_congr fun z => by simp [term,sub_mul]

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
