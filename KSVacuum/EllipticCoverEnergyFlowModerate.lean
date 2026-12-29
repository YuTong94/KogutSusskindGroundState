import KSVacuum.EllipticCoverEnergyFlowAllCells

/-!
# Absolute cell pairings on subexponentially growing fields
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

def Moderate (v : Energy.Lattice) (F : Coeff) :=
  ∀ γ : ℝ, 0 < γ → ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖F j‖ ≤ C * exp (γ * rootDist v j)

theorem BoundedData.moderate (b : BoundedData F) (v : Energy.Lattice) : Moderate v F := by
  obtain ⟨A,p,h⟩ := b
  exact fun γ w => ⟨A,p,fun j => (h j).trans (le_mul_of_one_le_right p
    (Real.one_le_exp (mul_nonneg w.le (root_nonneg v j))))⟩

theorem PolynomialGrowth.moderate (h : PolynomialGrowth W) (v : Energy.Lattice) :
    Moderate v (gradient W) := by
  intro γ p
  obtain ⟨C,q,b⟩ := h.controlled v W p
  exact ⟨C,q,fun j => (norm_sub_le _ _).trans (b j)⟩

theorem Moderate.sub (f : Moderate v F) (g : Moderate v G) : Moderate v (F-G) := by
  intro γ h
  obtain ⟨A,p,a⟩ := f γ h
  obtain ⟨B,q,b⟩ := g γ h
  refine ⟨A+B,add_nonneg p q,fun j => ?_⟩
  rw [Pi.sub_apply,add_mul]
  exact (norm_sub_le ..).trans (add_le_add (a j) (b j))

theorem term_bound (M : Matrix Index Index ℂ) (h : 0 < γ) {A B : ℝ} (p : 0 ≤ A) (q : 0 ≤ B)
    (a : ∀ i, ‖F i‖ ≤ A * exp (γ/2*rootDist v i))
    (b : ∀ i, ‖G i‖ ≤ B * exp (γ/2*rootDist v i)) (z : Index × Index) :
    ‖term M F G z‖ ≤ A * (B * weightedEntries v γ M z) := by
  rw [term,norm_mul,norm_mul,RCLike.norm_conj]
  refine (mul_le_mul (a _) (mul_le_mul_of_nonneg_right (b _) (norm_nonneg _))
    (by positivity) (by positivity)).trans ?_
  have e : exp (γ/2*rootDist v z.1) * exp (γ/2*rootDist v z.2) ≤
      exp (γ*max (rootDist v z.1) (rootDist v z.2)) := by
    rw [← exp_add,exp_le_exp]
    nlinarith [le_max_left (rootDist v z.1) (rootDist v z.2),
      le_max_right (rootDist v z.1) (rootDist v z.2)]
  unfold weightedEntries
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right e (norm_nonneg _)) q) p)
  exact le_of_eq (by ring)

theorem Localized.pair_sum (l : Localized v γ C M) (h : 0 < γ)
    (f : Moderate v F) (g : Moderate v G) : Summable (term M F G) := by
  obtain ⟨A,p,a⟩ := f _ (half_pos h)
  obtain ⟨B,q,b⟩ := g _ (half_pos h)
  exact Summable.of_norm_bounded ((l.1.mul_left B).mul_left A) (term_bound M h p q a b)

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
