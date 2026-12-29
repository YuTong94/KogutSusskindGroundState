import KSVacuum.EllipticCoverEnergyFlowSection

/-!
# Local polarization of the physical action on three continuous components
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

def density (c : ℝ) (U V : Fin 3 → E) :=
  (c:ℂ)⁻¹ * (⟪U 0,V 0⟫_ℂ + ⟪U 1,V 1⟫_ℂ) + c * ⟪U 2,V 2⟫_ℂ

def integralPair (c : ℝ) (F G : ℝ → Fin 3 → E) :=
  (1/2:ℂ) * ∫ t in (0:ℝ)..1, density c (F t) (G t)

theorem density_cont (c : ℝ) (f : Continuous F) (g : Continuous G) :
    Continuous (fun t => density c (F t) (G t)) := by
  unfold density
  fun_prop

theorem density_bound (hc : 0 < c) (e : scale c ≤ B) {U V : Fin 3 → E}
    (h : ∀ i, ‖U i‖ ≤ H) (p : ∀ i, ‖V i‖ ≤ P) :
    ‖density c U V‖ ≤ B*(H*P) := by
  have a := (norm_nonneg _).trans (h 0)
  have b := (norm_nonneg _).trans (p 0)
  have q := mul_nonneg a b
  have m (i : Fin 3) := (norm_inner_le_norm (𝕜 := ℂ) (U i) (V i)).trans
    (mul_le_mul (h i) (p i) (norm_nonneg _) a)
  rw [density]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_inv,Complex.norm_real,norm_of_nonneg hc.le]
  apply (add_le_add (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (m 0) (m 1))) (inv_nonneg.mpr hc.le))
    (mul_le_mul_of_nonneg_left (m 2) hc.le)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right e q)
  unfold scale
  rw [div_eq_mul_inv]
  linarith [mul_nonneg (inv_nonneg.mpr hc.le) q]

theorem integralPair_bound (hc : 0 < c) (e : scale c ≤ B)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i, ‖F t i‖ ≤ H)
    (p : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i, ‖G t i‖ ≤ P) :
    ‖integralPair c F G‖ ≤ B/2*(H*P) := by
  have b (t : ℝ) (ht : t ∈ Set.uIoc (0:ℝ) 1) : ‖density c (F t) (G t)‖ ≤ B*(H*P) := by
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact density_bound hc e (h _ ⟨ht.1.le,ht.2⟩) (p _ ⟨ht.1.le,ht.2⟩)
  rw [integralPair,norm_mul]
  apply (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const b)
    (norm_nonneg (1/2:ℂ))).trans_eq
  norm_num
  ring

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
