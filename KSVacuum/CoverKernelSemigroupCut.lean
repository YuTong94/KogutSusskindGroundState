import KSVacuum.PWHeatProjection

/-!
# Strong bounds from the finite spin projections
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro.Evolution
open Haar Tensor

variable {N m n : ℕ} (hn : 0 < N) {u v w : Hilbert N}

def mode (i : Multi N n) : Hilbert N := wave N (Tensor.psi i)

def coeff (i : Multi N n) (v : Hilbert N) : ℂ := ⟪mode i,v⟫_ℂ

def Compared (u v : Hilbert N) : Prop :=
  ∀ n (i : Multi N n), ‖coeff i u‖^2 ≤ (conj (coeff i v) * coeff i u).re

theorem compare_scalar {a b : ℝ} (p : 0 ≤ a) (q : a ≤ b) (z : ℂ) :
    ‖(a:ℂ) * z‖^2 ≤ (conj ((b:ℂ) * z) * ((a:ℂ) * z)).re := by
  rw [map_mul,Complex.conj_ofReal,mul_mul_mul_comm,Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_mul,
    ← Complex.ofReal_mul,Complex.ofReal_re,norm_mul,Complex.norm_real,Real.norm_of_nonneg p,mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

include hn

theorem projection_pair (u v : Hilbert N) (n : ℕ) :
    ⟪Poly.proj N n u,v⟫_ℂ = ∑ i : Multi N n, conj (coeff i u) * coeff i v := by
  rw [projection_wave hn,sum_inner]
  exact sum_congr rfl fun _ _ => inner_smul_left _ _ _

theorem Compared.pair (h : Compared u v) : ‖u‖^2 ≤ (⟪v,u⟫_ℂ).re := by
  have p : (⟪u,u⟫_ℂ).re = ‖u‖^2 := by
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [← p]
  refine le_of_tendsto_of_tendsto ((Poly.converges u).inner (𝕜 := ℂ)
    (tendsto_const_nhds (x := u))).re ((Poly.converges v).inner (𝕜 := ℂ)
    (tendsto_const_nhds (x := u))).re ?_
  filter_upwards with n
  change (⟪Poly.proj N n u,u⟫_ℂ).re ≤ (⟪Poly.proj N n v,u⟫_ℂ).re
  rw [projection_pair hn,projection_pair hn,Complex.re_sum,Complex.re_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
  exact h n i

theorem Compared.norm (h : Compared u v) : ‖u‖ ≤ ‖v‖ := by
  have r := (h.pair hn).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
  by_cases p : u = 0
  · rw [p,norm_zero]
    exact norm_nonneg _
  rw [sq] at r
  exact le_of_mul_le_mul_right r (norm_pos_iff.mpr p)

end KSVacuum.Physical.PW.Micro.Evolution
