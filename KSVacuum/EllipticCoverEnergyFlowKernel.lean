import KSVacuum.EllipticCoverEnergyFlowGram

/-!
# Absolute summability over ordered pairs of source links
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
variable (v : Energy.Lattice) {γ J : ℝ} {M : Matrix Index Index ℂ}

def weightedEntries (v : Energy.Lattice) (γ : ℝ) (M : Matrix Index Index ℂ)
    (z : Index × Index) :=
  exp (γ * max (rootDist v z.1) (rootDist v z.2)) * ‖M z.1 z.2‖

def Localized (v : Energy.Lattice) (γ J : ℝ) (M : Matrix Index Index ℂ) :=
  Summable (weightedEntries v γ M) ∧ (∑' z, weightedEntries v γ M z) ≤ J

theorem root_nonneg (i : Index) : 0 ≤ rootDist v i := by
  unfold rootDist radius
  positivity

theorem localize (p : 0 ≤ J) (h : 0 < γ)
    (l : ∀ i j, ‖M i j‖ ≤ J * exp (-γ * rootDist v i) * exp (-γ * rootDist v j)) :
    Localized v (γ/2) (J * shell (γ/2)^2) M := by
  let E (i : Index) := exp (-(γ/2)*rootDist v i)
  have a : HasSum E (shell (γ/2)) := exp_sum (half_pos h) v
  have w : 0 ≤ E := fun _ => (exp_pos _).le
  have u := (a.mul a (a.summable.mul_of_nonneg a.summable w w)).mul_left J
  have b (z : Index × Index) : weightedEntries v (γ/2) M z ≤ J * (E z.1 * E z.2) := by
    unfold weightedEntries E
    refine (mul_le_mul_of_nonneg_left (l z.1 z.2) (exp_pos _).le).trans ?_
    rw [mul_assoc J,mul_left_comm _ J,← exp_add,← exp_add,← exp_add]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) p
    have e := mul_le_mul_of_nonneg_left
      (max_le (le_add_of_nonneg_right (root_nonneg v z.2)) (le_add_of_nonneg_left
        (root_nonneg v z.1))) h.le
    linarith
  have r := Summable.of_nonneg_of_le (fun _ => mul_nonneg (exp_pos _).le (norm_nonneg _))
    b u.summable
  rw [Localized,sq]
  exact ⟨r,(r.tsum_le_tsum b u.summable).trans_eq u.tsum_eq⟩

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
