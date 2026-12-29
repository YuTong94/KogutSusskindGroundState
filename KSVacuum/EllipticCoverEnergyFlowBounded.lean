import KSVacuum.EllipticCoverEnergyFlowLocalTrace

/-!
# Bounded data and absolutely convergent contractions on the cover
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

def BoundedData (F : Coeff) := ∃ P : ℝ, 0 ≤ P ∧ ∀ i, ‖F i‖ ≤ P

def term (M : Matrix Index Index ℂ) (F G : Coeff) (z : Index × Index) :=
  conj (F z.1) * (G z.2 * M z.1 z.2)

def pairing (M : Matrix Index Index ℂ) (F G : Coeff) := ∑' z, term M F G z

theorem Localized.summable (p : Localized v γ C M) (h : 0 < γ)
    (u : BoundedData F) (r : BoundedData G) : Summable (term M F G) := by
  obtain ⟨A,a,b⟩ := u
  obtain ⟨B,m,n⟩ := r
  refine Summable.of_norm_bounded ((p.1.mul_left B).mul_left A) (fun z => ?_)
  have w : ‖M z.1 z.2‖ ≤ weightedEntries v γ M z :=
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg h.le
      (le_max_of_le_left (root_nonneg _ _))))
  rw [term,norm_mul,norm_mul,RCLike.norm_conj]
  exact mul_le_mul (b _) (mul_le_mul (n _) w (norm_nonneg _) m) (by positivity) a

theorem cofinal_square :
    Tendsto (fun J : Finset Index => J ×ˢ J) atTop atTop := by
  apply tendsto_atTop.mpr
  intro K
  filter_upwards [eventually_ge_atTop (K.image Prod.fst ∪ K.image Prod.snd)] with J h i hi
  exact mem_product.mpr ⟨h (mem_union_left _ (mem_image_of_mem _ hi)),
    h (mem_union_right _ (mem_image_of_mem _ hi))⟩

theorem pairing_limit (s : Summable (term M F G)) :
    Tendsto (fun J : Finset Index => contract J J M F G) atTop (𝓝 (pairing M F G)) := by
  have l : Tendsto (fun J : Finset Index => ∑ z ∈ J ×ˢ J, term M F G z)
      atTop (𝓝 (pairing M F G)) := s.hasSum.comp cofinal_square
  simpa only [sum_product,term,contract,mul_sum] using l

def Responses.value (F : Coeff) := (pairing (D.matrix v) F F).re

include hc z e w in
theorem Responses.value_limit (h : BoundedData F) :
    Tendsto (fun J => energyAt g f (D.lift J F) c v) atTop (𝓝 (D.value v F)) := by
  have l := (pairing_limit ((D.localized z hc e w v).summable v (half_pos (quarter_rate w).pos) h h)).re
  refine l.congr' (Eventually.of_forall fun J => ?_)
  rw [D.contract_eq z hc v J J F F (D.achieves z hc J F) (D.achieves z hc J F),← energyAt_eq]
  rfl

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
