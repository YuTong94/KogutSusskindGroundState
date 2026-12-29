import KSVacuum.EllipticCoverEnergyFlowCombine

/-!
# Exact finite contractions against the cover matrix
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

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {c B H P t : ℝ} {F G : ℝ → Fin 3 → E}
variable (J K : Finset I) (A : I → ℝ → Fin 3 → E) (b d : I → ℂ)

theorem integralPair_first (c : ℝ) (h : ∀ i, Continuous (A i)) (f : Continuous F) :
    integralPair c (combine J A b) F = ∑ i ∈ J, conj (b i) * integralPair c (A i) F := by
  rw [← integralPair_conj c (combine_cont J A b h) f,integralPair_sum J A b c h f,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_mul,integralPair_conj c (h i) f]

def contract (J K : Finset I) (M : Matrix I I ℂ) (b d : I → ℂ) :=
  ∑ i ∈ J, conj (b i) * ∑ j ∈ K, d j * M i j

theorem gram_contract (c : ℝ) (h : ∀ i, Continuous (A i)) :
    contract J K (gram c A) b d =
      integralPair c (combine J A b) (combine K A d) := by
  rw [integralPair_first J A b c h (combine_cont K A d h),contract]
  exact sum_congr rfl fun i _ => by rw [integralPair_sum K A d c h (h i)]; rfl

open PeriodicGrid Fin.CommRing
variable {r : ℕ} {g f g' f' : AxisMap k} {j : Index}
  {B c α R t : ℝ} {a : Fin 3} {x y τ u v : ℤ}
  {X Y : VectorField Energy.Lattice 2}
open PeriodicGrid.Forms
variable {S : Finset Point} {v : Energy.Lattice} {U : Coeff}
variable (z : CompleteGrid g f c B α) (hc : 0 < c) (e : scale c ≤ B) (w : Rate B α)
    (D : Responses g f c) (v : Energy.Lattice)
variable (L M : Finset Index) (P Q : Coeff)

theorem Responses.sample_sum :
    (fun t => samples g f v c t (D.lift L P)) = combine L (D.curve v) P := by
  funext t i
  change restrictCell g f v ((insideMap k c t (∑ j ∈ L, P j • D.field j)) i) = _
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,combine]
  rfl

include hc z in
theorem Responses.contract_eq (u : Achieves g f c (trunc L P) X)
    (q : Achieves g f c (trunc M Q) Y) :
    contract L M (D.matrix v) P Q =
      integralPair c (fun t => samples g f v c t X) (fun t => samples g f v c t Y) := by
  rw [Responses.matrix,gram_contract _ _ _ _ _ _ (D.cont v),← D.sample_sum v L P,
    ← D.sample_sum v M Q]
  congr 1
  · funext t i
    rw [samples,samples,D.inside_eq z hc L P u t]
  funext t i
  rw [samples,samples,D.inside_eq z hc M Q q t]

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
