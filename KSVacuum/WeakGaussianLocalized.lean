import KSVacuum.WeakGaussianDecay

/-!
# An exponentially localized Gaussian Hessian uniformly in the spatial volume
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open KSVacuum.Hessian.Cover
open CircleLog

namespace Cells

variable {P I J : Type} {α B : ℝ}

open Uneven.Slab.Elliptic.Exhaustion
open Energy.Flow
variable {k : ℕ} {L : Type} {g f : Uneven.AxisMap k}
  {c γ C R A W : ℝ} {D : Responses g f c}
  {roots : L → Energy.Lattice} {U : Index → I × ℤ → ℝ}

theorem factor_nonneg (γ C R : ℝ) : 0 ≤ factor γ C R := by
  unfold factor
  positivity

theorem Stencil.term_bound (u : Stencil roots U A R) (s : Assignment D γ C W) (p : 0 < γ)
    (i : I) (z : Atom L I) :
    exp (rate γ * |((terms D roots U).delay z:ℝ)|) * |(terms D roots U).row i z| ≤
      factor γ C R * charge (rate γ) roots U i z := by
  rcases z with ⟨⟨a,b⟩,⟨v,j⟩,k⟩
  rw [Terms.row]
  by_cases e : j.1 = i
  · rw [ite_eq_left (show ((terms D roots U).left ((a,b),(v,j),k)).1 = i from e)]
    simp only [Terms.delay,terms,charge,column,ite_eq_left e]
    by_cases h : U (link roots a v) j = 0
    · simp [h]
    by_cases l : U (link roots b v) k = 0
    · simp [l]
    rw [abs_mul,abs_mul (U _ _),← mul_assoc,← mul_assoc (factor γ C R)]
    exact mul_le_mul_of_nonneg_right
      (split_decay p (u.time_diff v a b j k h l)
        (response_bound (roots := roots) s v a b)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [ite_eq_right (show ((terms D roots U).left ((a,b),(v,j),k)).1 ≠ i from e)]
  simp [charge,column,e]

theorem Stencil.control (u : Stencil roots U A R) (s : Assignment D γ C W) (p : 0 < γ) :
    (terms D roots U).Control (rate γ) (price γ C A R) := by
  intro i
  exact ((u.charge_mass (rate_pos p) i).scale (factor_nonneg γ C R)).mono
    (fun _ => mul_nonneg (exp_pos _).le (abs_nonneg _)) (u.term_bound s p i)

theorem Stencil.localized [Fintype I] (u : Stencil roots U A R)
    (s : Assignment D γ C W) (p : 0 < γ) :
    CircleLog.Localized (rate γ) (price γ C A R) (complexKernel (kernel D roots U)) :=
  (u.control s p).localized

end Cells

end KSVacuum.Weak.Gaussian
