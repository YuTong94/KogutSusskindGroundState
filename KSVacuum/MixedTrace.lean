import KSVacuum.LocalError

/-!
# Convergence with one positive interval of exact heat

The exact interval can vary with the discretization. Its positive
lower bound gives a single summable majorant for all diagonal sums.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion Transfer Real Scalar

variable {N m : ℕ} (p : Problem N m)

namespace Problem

variable {t δ τ : ℝ} (ht : 0 < t) (hd : 0 < δ) {v w : RealSpace N}

variable {d : ℕ → ℝ} (h : ∀ n, 0 < d n) (hd0 : Tendsto d atTop (𝓝 0))

variable {l : ℕ → ℕ} {s : ℝ}

include h hd0 in
theorem mode_limit (hl : Tendsto (fun n => (l n:ℝ)*d n) atTop (𝓝 s)) (i : ℕ) :
    Tendsto (fun n => p.approxOp (h n) (l n) (p.basisReal i)) atTop
      (𝓝 (decay p.level s i • p.basisReal i)) := by
  have a := hl.mul (p.step_consistent h hd0 i).norm
  rw [norm_zero,mul_zero] at a
  have b : Tendsto (fun n => p.approxOp (h n) (l n) (p.basisReal i) -
      decay p.level (l n * d n) i • p.basisReal i) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [dist_zero_right]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a
      (fun _ => norm_nonneg _) (fun n => p.power_error (h n) i (l n))
  have c := b.add ((hl.neg.mul_const (p.level i)).rexp.smul
    (tendsto_const_nhds (x := p.basisReal i)))
  simpa only [decay,sub_add_cancel,zero_add] using c

theorem approx_diagonal_bound (l i : ℕ) :
    ‖⟪p.basisReal i,p.approxOp hd l (p.basisReal i)⟫_ℝ‖ ≤ 1 := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [p.basis_orth.norm_eq_one,one_mul]
  exact ((p.approxOp hd l).le_opNorm _).trans (by rw [p.basis_orth.norm_eq_one,mul_one]
                                                  exact p.approx_norm hd l)

include h hd0 in
theorem mixed_trace_limit {u : ℕ → ℝ} (hu : ∀ n, 0 < u n) (hτ : 0 < τ)
    (ht : Tendsto u atTop (𝓝 τ)) (hb : ∀ n, τ ≤ u n)
    (hl : Tendsto (fun n => (l n:ℝ)*d n) atTop (𝓝 s)) :
    Tendsto (fun n => (p.heatExpansion (hu n) 0).test (p.approxOp (h n) (l n))) atTop
      (𝓝 (p.spectrum.Z (τ+s))) := by
  let f (n i : ℕ) := decay p.level (u n) i * ⟪p.basisReal i,p.approxOp (h n) (l n) (p.basisReal i)⟫_ℝ
  have a (i : ℕ) : Tendsto (fun n => f n i) atTop (𝓝 (decay p.level (τ+s) i)) := by
    have e := (ht.neg.mul_const (p.level i)).rexp.mul
      ((tendsto_const_nhds (x := p.basisReal i)).inner (𝕜 := ℝ) (p.mode_limit h hd0 hl i))
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,p.basis_orth.norm_eq_one,one_pow,
      mul_one,decay,← exp_add,show -τ*p.level i + -s*p.level i = -(τ+s)*p.level i by ring] at e
    exact e
  have b (n i : ℕ) : ‖f n i‖ ≤ decay p.level τ i := by
    dsimp only [f,decay]
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    refine (mul_le_of_le_one_right (exp_pos _).le (p.approx_diagonal_bound (h n) _ _)).trans ?_
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hb n)) (p.nonneg i))
  have k := tendsto_tsum_of_dominated_convergence (f := f) (p.heat τ hτ) a
    (Eventually.of_forall b)
  apply k.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only [Expansion.test]
  rw [p.heat_decay]
  rfl

end Problem
end KSVacuum.Physical
