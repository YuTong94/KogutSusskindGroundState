import KSVacuum.CoverKernelSemigroupStep
import KSVacuum.CoverKernelSemigroupFubini

/-!
# Contraction and propagation of the dyadic time step error
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro.Evolution
open Haar Tensor

open Scalar
variable {N : ℕ} (hn : 0 < N) {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
  (V : Scalar N) (p : ∀ U, 0 ≤ V U) {v w : Hilbert N}

theorem double_error (A : Hilbert N →ₗ[ℂ] Hilbert N)
    (b : ∀ u, ‖A u‖ ≤ ‖u‖) {r : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (v : Hilbert N) :
    ‖A (A v) - exp (-s*r) • v‖ ≤ 2 * ‖A v - exp (-(s/2)*r) • v‖ := by
  let u := exp (-(s/2)*r)
  have t : exp (-s*r) = u*u := by
    unfold u
    rw [← exp_add]
    congr 1
    ring
  have h : 0 < u := exp_pos _
  have e : u ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos hs).le) hr)
  have d : A (A v) - exp (-s*r) • v = A (A v-u • v) + u • (A v-u • v) := by
    rw [t,map_sub,LinearMap.map_smul_of_tower,smul_sub,smul_smul]
    abel
  rw [d,two_mul]
  refine (norm_add_le _ _).trans (add_le_add (b _) ?_)
  rw [norm_smul,Real.norm_of_nonneg h.le]
  exact mul_le_of_le_one_left (norm_nonneg _) e

def evolve (n : ℕ) : Hilbert N →ₗ[ℂ] Hilbert N :=
  operator (dyadic_continuous ha hs V.continuous n)

theorem evolve_succ (n : ℕ) (v : Hilbert N) :
    evolve ha hs V (n+1) v =
    evolve ha (half_pos hs) V n (evolve ha (half_pos hs) V n v) :=
  operator_chain (dyadic_continuous ha (half_pos hs) V.continuous n)
    (dyadic_continuous ha (half_pos hs) V.continuous n) v

include hn p

theorem evolve_norm (n : ℕ) (v : Hilbert N) : ‖evolve ha hs V n v‖ ≤ ‖v‖ := by
  induction n generalizing s v with
  | zero => exact advance_norm hn ha hs V p v
  | succ n ih =>
    rw [evolve_succ]
    exact (ih (half_pos hs) _).trans (ih (half_pos hs) v)

theorem evolve_error {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (v : Hilbert N) :
    ‖evolve ha hs V n v - exp (-s*r) • v‖ ≤
      2^n * ‖advance ha (show 0 < s/2^n from by positivity) V v - exp (-(s/2^n)*r) • v‖ := by
  induction n generalizing s with
  | zero =>
    simpa only [pow_zero,div_one,one_mul] using! (le_refl ‖advance ha hs V v - exp (-s*r) • v‖)
  | succ n ih =>
    rw [evolve_succ]
    refine (double_error _ (evolve_norm hn ha (half_pos hs) V p n) hr hs v).trans
      ((mul_le_mul_of_nonneg_left (ih (half_pos hs)) zero_le_two).trans_eq ?_)
    simp only [pow_succ',div_div,mul_assoc]

end KSVacuum.Physical.PW.Micro.Evolution
