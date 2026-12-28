import KSVacuum.HeatComparison

/-!
# Comparison on all nonnegative states at a common total time
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion

variable {N m : ℕ} {hn : 0 < N} {hm : 1 < m} {j : Sector}
open Scalar


namespace Scalar
variable (f : Scalar N) (v : RealSpace N)

theorem real_value_at : ∀ᵐ U ∂law N, onReal f v U = f U * v U := by
  have a := real_value (onReal f v)
  rw [real_action] at a
  filter_upwards [a,real_value v,value f (includeReal N v)] with U e h k
  apply Complex.ofReal_injective
  rw [← e,k,h,Complex.ofReal_mul]

theorem onReal_bounds {c : ℝ} (h : ∀ U, f U ∈ Set.Icc c 1) (hv : 0 ≤ v) :
    onReal f v ∈ Set.Icc (c • v) v := by
  refine ⟨(Lp.coeFn_le _ _).mp ?_,(Lp.coeFn_le _ _).mp ?_⟩
  · filter_upwards [real_value_at f v,Lp.coeFn_smul c v,(Lp.coeFn_nonneg _).mpr hv] with U a b k
    rw [a,b,Pi.smul_apply,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h U).1 k
  · filter_upwards [real_value_at f v,(Lp.coeFn_nonneg _).mpr hv] with U a k
    rw [a]
    exact mul_le_of_le_one_left k (h U).2

theorem onReal_contraction {c : ℝ} (hc : 0 ≤ c) (h : ∀ U, f U ∈ Set.Icc c 1) :
    ‖onReal f‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  rw [← real_norm,real_action]
  apply (norm_bound _ _).trans
  rw [real_norm]
  refine mul_le_mul_of_nonneg_right ((ContinuousMap.norm_le _ zero_le_one).mpr ?_) (norm_nonneg _)
  intro U
  rw [Real.norm_eq_abs,abs_of_nonneg (hc.trans (h U).1)]
  exact (h U).2

end Scalar

theorem scaled_le {v w : RealSpace N} {c : ℝ} (hc : 0 ≤ c) (h : v ≤ w) :
    c • v ≤ c • w := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [Lp.coeFn_smul c v,Lp.coeFn_smul c w,(Lp.coeFn_le _ _).mpr h] with U a b k
  rw [a,b,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left k hc

theorem scaled_pos {v : RealSpace N} {c : ℝ} (hc : 0 ≤ c) (h : 0 ≤ v) : 0 ≤ c • v := by
  simpa only [smul_zero] using scaled_le hc h

open Transfer Real
namespace Problem
variable (p : Problem N m) {δ t : ℝ} (hd : 0 < δ) {v : RealSpace N}

def approxOp (hd : 0 < δ) (l : ℕ) := (p.bare.stepOp hd p.u)^l

include hd in
theorem kick_bounds (hv : 0 ≤ v) :
    onReal (p.bare.weight δ p.u) v ∈ Set.Icc (exp (-δ*p.shift) • v) v := by
  rw [show -δ*p.shift = -(p.u*δ)*(16/p.bare.x) by change -δ*(16*p.u/p.x) = -(p.u*δ)*(16/p.x); ring]
  exact onReal_bounds _ _ (p.bare.weight_range hd p.hu) hv

include hd in
theorem kick_pos (hv : 0 ≤ v) : 0 ≤ onReal (p.bare.weight δ p.u) v := by
  exact le_trans (scaled_pos (exp_pos _).le hv) (p.kick_bounds hd hv).1

theorem approx_pos (l : ℕ) (hv : 0 ≤ v) : 0 ≤ p.approxOp hd l v := by
  induction l with
  | zero => rw [approxOp,pow_zero]; exact hv
  | succ l ih =>
    rw [approxOp,pow_succ']
    exact p.kick_pos hd (p.bare.heat_nonnegative hd ih)

theorem approx_norm (l : ℕ) : ‖p.approxOp hd l‖ ≤ 1 := by
  let : Nontrivial (RealSpace N) := ⟨⟨_,_,p.basis_orth.ne_zero 0⟩⟩
  rw [approxOp,stepOp]
  refine (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) ?_)
  apply (norm_mul_le _ _).trans
  have t := onReal_contraction _ (exp_pos _).le (p.bare.weight_range hd p.hu)
  exact (mul_le_mul_of_nonneg_left (p.bare.heat_contraction hd (p.bare.nonneg 0))
    (norm_nonneg _)).trans (by rw [mul_one]; exact t)

end Problem
end KSVacuum.Physical
