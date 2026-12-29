import KSVacuum.EllipticCoverEnergyFlowWork

/-!
# Absolutely continuous temporal-gauge competitors with finite integrated action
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

variable (k : ℕ) {c t : ℝ} (X Y : Fields₂)
variable {F V : ℝ → Fields₂}

/-- Only the two spatial components enter the path space and its energy.
The third slot allows the same field type for both states and curvatures. -/
def SamePair (X Y : Fields₂) := X 0 = Y 0 ∧ X 1 = Y 1

def intensity (c : ℝ) (V : Fields₂) :=
  c⁻¹ * (‖V 0‖^2 + ‖V 1‖^2) + c * ‖V 2‖^2

def strength (k : ℕ) (F V : Fields₂) : Fields₂ := ![V 0,V 1,magnetic axes k F]

structure Path (k : ℕ) (c : ℝ) (X : Fields₂) where
  field : ℝ → Fields₂
  rate : ℝ → Fields₂
  ac : AbsolutelyContinuousOnInterval field 0 1
  deriv : AlmostDeriv field rate
  left : SamePair (field 0) X
  right : SamePair (field 1) (upper k X)
  finite : IntervalIntegrable (fun t => intensity c (strength k (field t) (rate t)))
    MeasureTheory.volume 0 1

def Path.value (A : Path k c X) :=
  (∫ t in (0:ℝ)..1, intensity c (strength k (A.field t) (A.rate t))) / 2

def reduced (k : ℕ) (c : ℝ) (X : Fields₂) (t : ℝ) :=
  X + integral axes k c t X

theorem reduced_deriv (c t : ℝ) :
    HasDerivAt (reduced k c X) (inside axes k c t X) t := by
  apply hasDerivAt_pi.mpr
  intro i
  exact (integral_deriv axes k c t X i).const_add (X i)

theorem reduced_start (c : ℝ) : reduced k c X 0 = X := by
  funext i
  simp [reduced,integral]

theorem reduced_end (hc : 0 < c) :
    SamePair (reduced k c X 1) (upper k X) := by
  have a (i : Fin 3) (hi : i ≠ 2) := end_hilbert k hc X hi
  have q := a 0 (by decide)
  have r := a 1 (by decide)
  simp [trajectory,direction] at q r
  constructor
  · change X 0 + integral axes k c 1 X 0 = X 0 + electricX axes k X
    rw [electricX,← q]
    abel
  change X 1 + integral axes k c 1 X 1 = X 1 + electricY axes k X
  rw [electricY,← r]
  abel

theorem reduced_strength (c t : ℝ) :
    strength k (reduced k c X t) (inside axes k c t X) = inside axes k c t X := by
  funext i
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · rfl
  · rfl
  change magnetic axes k (X + integral axes k c t X) = _
  rw [show magnetic axes k (X + integral axes k c t X) =
    magnetic axes k X + magnetic axes k (integral axes k c t X) by
      simp only [magnetic,Pi.add_apply,grad_add]; abel,curl_integral,add_sub_cancel]

theorem intensity_cont (c : ℝ) :
    Continuous (fun u => intensity c (inside axes k c u X)) := by
  have h := continuous_inside axes k c X
  unfold intensity
  fun_prop

def optimal (hc : 0 < c) : Path k c X where
  field := reduced k c X
  rate := fun t => inside axes k c t X
  ac := ac_of_derivative (reduced_deriv k X c) (continuous_inside axes k c X)
  deriv := Eventually.of_forall fun t _ => reduced_deriv k X c t
  left := by rw [reduced_start]; exact ⟨rfl,rfl⟩
  right := reduced_end k X hc
  finite := by
    simp_rw [reduced_strength]
    exact (intensity_cont k X c).intervalIntegrable _ _

end Flow

end Energy

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
