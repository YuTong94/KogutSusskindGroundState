import KSVacuum.CoverKernelRunRoom
import KSVacuum.CoverKernelFineRegular

/-!
# Terminal box size and both temporal periods on the shrinking range
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

open MeasureTheory TimeRing Physical Mesh Mesh.RunPlan
open Uneven.Slab.Elliptic Uneven.Slab
open scoped ENNReal

variable {N m : ℕ} {hm : 1 < m} {x c : ℝ} {g : Weak.Split m hm N x}

def FineRoom (m : ℕ) (x : ℝ) :=
  8 < Weak.R x ∧ x < 1 ∧ m * Weak.R x^2 * x^3 ≤ 1

theorem fine_room (m : ℕ) : Weak.small (FineRoom m) := by
  apply ((Weak.log_large 9).and
    (Weak.eventual_decay (by norm_num : (0:ℝ) < 3) m 2 zero_lt_one)).mono
  rintro x _ u ⟨h,k⟩
  refine ⟨lt_of_lt_of_le (by norm_num : (8:ℝ) < 9) ((le_max_right ..).trans h),u,?_⟩
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, rpow_natCast] at k
  exact k

theorem FineRoom.box (e : FineRoom m x) (hx : 0 < x) (g : Weak.Split m hm N x) :
    x^2 ≤ √g.b := by
  have p : 0 < Weak.R x := lt_trans (by norm_num) e.1
  apply le_sqrt_of_sq_le
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (m:ℝ)*Weak.R x^2)
  calc
    _ = x * ((m:ℝ)*Weak.R x^2*x^3) := by ring
    _ ≤ x := mul_le_of_le_one_right hx.le e.2.2
    _ ≤ _ := by rw [← mul_assoc]; exact g.grid.lower.le

theorem FineRoom.small (e : FineRoom m x) (hx : 0 < x) : x/Weak.R x^2 ≤ 1 :=
  (spacing_le_size x ((by norm_num : (1:ℝ) < 8).trans e.1).le hx).trans e.2.1.le

variable {θ : Oscillator.Threshold} {r l : ℕ}

theorem period_limits (hc : 0 < c) (hx : 0 < x) (e : l = roundedCount θ c g.b x r)
    (p : 0 < r) (u : r ≤ 2) : 2 ≤ l ∧ l ≤ 2*θ.periods (c*g.b/x) := by
  have g₀ := rounded_pos θ hc hx g.grid.cut.pos p
  have d := rounded_multiple θ c g.b x r
  rw [e]
  refine ⟨by omega,?_⟩
  exact (Nat.mul_le_mul_left _ u).trans_eq (mul_comm _ _)

end KSVacuum.Haar.Forest.Rect.Slices
