import KSVacuum.GaussianTail
import KSVacuum.TerminalCoercivity

/-!
# The smaller Gaussian cube of §6.1

Use a Euclidean ball, which also fits inside the coordinate cube.
The estimate is uniform over twists and arbitrary terminal Hessians
satisfying the indicated quadratic inequalities.
-/

noncomputable section
open Real MeasureTheory
namespace KSVacuum.Weak

def ρ : ℝ := 99/200

theorem tail_threshold {M C D : ℝ} (hm : 0 ≤ M) (hd : 0 ≤ D) (k : ℕ) :
    small fun x => ∀ (n : ℕ) (V : ℝ), 0 ≤ V → (n:ℝ) ≤ D * R x^6 →
      V ≤ C * R x^k * x → 2*(M+n*log 2)*V ≤ (x^ρ)^2 := by
  have he := eventual_decay (by norm_num : (0:ℝ) < 1/100)
    (2*(M+D*log 2)*C) (6+k) zero_lt_one
  apply ((log_large 1).and he).mono
  rintro x hx _ ⟨hR,h⟩ n V hV hn hv
  have hr : 1 ≤ R x := by simpa using hR
  have h₁ := one_le_pow₀ hr (n := 6)
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  have e : M + n*log 2 ≤ (M+D*log 2)*R x^6 := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hm,mul_le_mul_of_nonneg_right hn hl]
  calc
    _ ≤ 2*((M+D*log 2)*R x^6)*(C*R x^k*x) := by gcongr
    _ = 2*(M+D*log 2)*C*R x^(6+k) * x^(1/100:ℝ) * (x^ρ)^2 := by
      have f : x ^ (1/100:ℝ) * (x^ρ)^2 = x := by
        rw [← rpow_mul_natCast hx.le,← rpow_add hx,show (1/100:ℝ)+ρ*(2:ℕ) = 1 by
          norm_num [ρ],rpow_one]
      rw [mul_assoc _ (x^(1/100:ℝ)),f,pow_add]
      ring
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) h

open scoped Quaternion
open Hodge
variable {L M : ℕ} {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- Edge and vertex coordinates in an arbitrary orthonormal convention.
The time permutation may cross a twisted seam at any step. -/
structure Layers (E : Type*) [NormedAddCommGroup E] (L : ℕ) (ι : Type*) [Fintype ι] where
  spatial : E → ι → Links
  temporal : E → ι → Frame
  next : ι → ι
  twist : ι → ℍ →ₗᵢ[ℝ] ℍ
  norm : ∀ z, ‖z‖^2 = ∑ j, (totalMass L (spatial z j) + mass L (temporal z j))
  periodic : ∀ z j, Periodic L (spatial z j)
  angular : ∀ z j, Angular (spatial z j)
  tree : ∀ z j, ZeroTree L (spatial z j)
  root : ∀ z j, temporal z j 0 = 0

namespace Layers
variable (a : Layers E L ι)

def fieldCost (z : E) (j : ι) :=
  mass L (curl (a.spatial z j)) +
  totalMass L (mixed (a.spatial z j) (a.spatial z (a.next j)) (a.temporal z j)
    (a.twist j).toLinearMap)

def cost (r : Plan L M) (z : E) :=
  ∑ j, (a.fieldCost z j + pinMass r (a.spatial z j))

theorem coercive (r : Plan L M) (hl : 0 < L) (z : E) :
    ‖z‖^2 ≤ 60*(L:ℝ)^6 * a.cost r z := by
  rw [a.norm,cost,Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => layer r hl (a.periodic z j) (a.angular z j)
    (a.tree z j) (a.tree z (a.next j)) (a.root z j) (a.twist j).toLinearMap)

theorem quadratic [InnerProductSpace ℝ E] (r : Plan L M) (hl : 0 < L) {Q : E → ℝ} (h : Continuous Q)
    (hh : ∀ z, Q ((2:ℝ)⁻¹ • z) = Q z / 4) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hf : ∀ z, (∑ j, a.fieldCost z j) ≤ u * Q z)
    (hp : ∀ z, (∑ j, pinMass r (a.spatial z j)) ≤ v * Q z) :
    Quadratic Q (60*(L:ℝ)^6 * (u+v)) := by
  refine ⟨h,by positivity,?_,hh⟩
  intro z
  apply (a.coercive r hl z).trans
  rw [cost,Finset.sum_add_distrib,mul_assoc _ (u+v),add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (hf z) (hp z)) (by positivity)

end Layers
end KSVacuum.Weak
