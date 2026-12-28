import KSVacuum.WindowFamily

/-!
# Explicit radii for both contractions

Only the common geometric and analytic constants enter these thresholds.
-/

noncomputable section
open Finset Real
namespace KSVacuum.Hessian
open Cube.Matrix Matrix

variable {I J : Type} [Fintype I] [Fintype J]
variable {α C c η M a b L U V B : ℝ} {k : ℕ}

variable {H K : Mat I} {G : Grid I}
open Metric intervalIntegral
variable {A : ℝ → Mat I} {R : ℝ} {x y : I → ℝ}
  {Q : (I → ℝ) → Mat I} {E : (I → ℝ) → ℝ} {F : (I → ℝ) → (I → ℝ)}
  {t : ℝ}

def cap (d : ℝ) := 1 / (2*(1+|d|))

theorem cap_pos (d : ℝ) : 0 < cap d := by unfold cap; positivity

theorem cap_bound {d r : ℝ} (hr : 0 ≤ r) (p : r ≤ cap d) : d * r ≤ 1/2 := by
  have l := (le_div_iff₀ (by positivity)).mp p
  linarith [mul_le_mul_of_nonneg_right (le_abs_self d) hr]

def cubeSize (V α c M L : ℝ) (k : ℕ) :=
  min (cap (sensitivity α c M V k*L))
    (cap (rootCost V α c (2*M) k * (2*sqrtSlope V α c (2*M) k*L)))

def force (V α c M R : ℝ) (k : ℕ) :=
  R / (4*(1+|sensitivity α c M V k|))

theorem cubeSize_pos (V α c M L : ℝ) (k : ℕ) : 0 < cubeSize V α c M L k :=
  lt_min (cap_pos _) (cap_pos _)

theorem force_pos (V α c M : ℝ) (k : ℕ) (hr : 0 < R) :
    0 < force V α c M R k := by unfold force; positivity

theorem force_bound (h : ‖x‖ ≤ force V α c M R k) :
    2*sensitivity α c M V k * ‖x‖ ≤ R/2 := by
  have e := (le_div_iff₀ (by positivity)).mp h
  linarith [mul_le_mul_of_nonneg_right (le_abs_self (sensitivity α c M V k)) (norm_nonneg x),
    norm_nonneg x]

theorem contractions (hr : 0 ≤ R) (h : R ≤ cubeSize V α c M L k) :
    sensitivity α c M V k * (L*R) ≤ 1/2 ∧ Small V α c (2*M) k (2*L) (R/2) := by
  obtain ⟨a,b⟩ := le_min_iff.mp h
  refine ⟨by rw [← mul_assoc]; exact cap_bound hr a,?_⟩
  unfold Small
  exact le_trans (le_of_eq (by ring)) (cap_bound hr b)

end KSVacuum.Hessian
