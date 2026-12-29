import KSVacuum.EllipticCoverCompactness
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Four-neighbor walks on the cover and bounded pointwise limits
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace Exhaustion

variable {a c H : ℝ} {x y : ℤ} {U V : PlaneC}

def Bounded (U : PlaneC) (H : ℝ) := ∀ x y, ‖U x y‖ ≤ H

namespace Walk

def step (U : PlaneC) (x y : ℤ) :=
  (4:ℂ)⁻¹ * ((U (x+1) y + U (x-1) y) + (U x (y+1) + U x (y-1)))

def iter : ℕ → PlaneC → PlaneC
  | 0, U => U
  | j+1, U => step (iter j U)

theorem step_bound (h : Bounded U H) : Bounded (step U) H := by
  intro x y
  rw [step,norm_mul,norm_inv,Complex.norm_ofNat]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _)))
    (by norm_num : 0 ≤ (4:ℝ)⁻¹)) ?_
  linarith [h (x+1) y,h (x-1) y,h x (y+1),h x (y-1)]

theorem bounded (h : Bounded U H) (n : ℕ) : Bounded (iter n U) H := by
  induction n with
  | zero => exact h
  | succ n ih => exact step_bound ih

theorem step_limit {F : ℕ → PlaneC}
    (h : ∀ x y, Tendsto (fun d => F d x y) atTop (𝓝 (U x y))) (x y : ℤ) :
    Tendsto (fun d => step (F d) x y) atTop (𝓝 (step U x y)) :=
  tendsto_const_nhds.mul (((h (x+1) y).add (h (x-1) y)).add
    ((h x (y+1)).add (h x (y-1))))

theorem limit {F : ℕ → PlaneC}
    (h : ∀ x y, Tendsto (fun d => F d x y) atTop (𝓝 (U x y))) (n : ℕ) (x y : ℤ) :
    Tendsto (fun d => iter n (F d) x y) atTop (𝓝 (iter n U x y)) := by
  induction n generalizing x y with
  | zero => exact h x y
  | succ n ih => exact step_limit (F := fun d => iter n (F d)) ih x y

theorem apply_step (n : ℕ) : iter n (step U) = iter (n+1) U := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg step ih

theorem affine (A B : ℂ) (n : ℕ) :
    iter n (fun x y => A * U x y + B * V x y) =
      fun x y => A * iter n U x y + B * iter n V x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x y
    simp only [iter,ih,step]
    ring

end Walk

end Exhaustion

end KSVacuum.Uneven.Slab.Elliptic
