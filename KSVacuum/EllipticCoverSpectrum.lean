import KSVacuum.EllipticCoverWalkPeriodic

/-!
# Summable superpositions of the massive walk resolvents
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

variable {A : ℕ → ℝ} {φ : ℝ → ℝ} {c D H p : ℝ} {U : PlaneC} {x y : ℤ}
namespace Spectrum

def term (k : ℕ) (c : ℝ) (A : ℕ → ℝ) (U : PlaneC) (x y : ℤ) (n : ℕ) :=
  (A n:ℂ) * Walk.resolvent k (Slab.mass c n) U x y

def apply (k : ℕ) (c : ℝ) (A : ℕ → ℝ) (U : PlaneC) (x y : ℤ) :=
  ∑' n, term k c A U x y n

def Series (c : ℝ) (A : ℕ → ℝ) (φ : ℝ → ℝ) :=
  ∀ ⦃p : ℝ⦄, 0 ≤ p → HasSum (fun n => A n / ((Slab.mass c n)^2 + p^2)) (φ p)

def cap (c D H : ℝ) (n : ℕ) := D * (1 / (Slab.mass c n)^2 * H)

theorem cap_sum (hc : 0 < c) (D H : ℝ) : HasSum (cap c D H) (D * (c^2/6 * H)) :=
  ((mass_sum hc).mul_right H).mul_left D

variable (hc : 0 < c) (ha : ∀ n, |A n| ≤ D)
include hc ha

theorem bound (h : Bounded U H) (k : ℕ) (x y : ℤ) (n : ℕ) :
    ‖term k c A U x y n‖ ≤ cap c D H n := by
  rw [term,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (ha n) (Walk.result_bound h k (Slab.mass_pos hc n) x y)
    (norm_nonneg _) ((abs_nonneg _).trans (ha n))

theorem absolute (h : Bounded U H) (k : ℕ) (x y : ℤ) :
    Summable (fun n => ‖term k c A U x y n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (bound hc ha h k x y)
    (cap_sum hc D H).summable

theorem result_bound (h : Bounded U H) (k : ℕ) : Bounded (apply k c A U) (D * (c^2/6 * H)) := by
  intro x y
  have u := absolute hc ha h k x y
  exact (norm_tsum_le_tsum_norm u).trans
    ((u.tsum_le_tsum (bound hc ha h k x y) (cap_sum hc D H).summable).trans_eq
      (cap_sum hc D H).tsum_eq)

theorem result_limit {F : ℕ → PlaneC} (hb : ∀ d, Bounded (F d) H)
    (h : ∀ x y, Tendsto (fun d => F d x y) atTop (𝓝 (U x y))) (k : ℕ) (x y : ℤ) :
    Tendsto (fun d => apply k c A (F d) x y) atTop (𝓝 (apply k c A U x y)) :=
  tendsto_tsum_of_dominated_convergence (f := fun d n => term k c A (F d) x y n)
    (cap_sum hc D H).summable
    (fun n => tendsto_const_nhds.mul (Walk.result_limit hb h k (Slab.mass_pos hc n) x y))
    (Eventually.of_forall fun d => bound hc ha (hb d) k x y)

end Spectrum

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
