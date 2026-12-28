import KSVacuum.ResolventOrder

/-!
# Form comparison implies heat-kernel comparison

The scalar shifts are retained through the implicit approximation.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Transfer

variable {N m : ℕ} (p : Problem N m) {t : ℝ}

namespace Problem
variable {s : ℝ} {v : Hilbert N}

variable {q : Problem N m} {f g v₁ v₂ : RealSpace N} {c d : ℝ}

open Real

theorem iterate_state (hs : 0 < s) (hc : 0 ≤ c) (hf : 0 ≤ f) (n : ℕ) (hn : 0 < n) :
    p.InState ((p.advance hs hc)^[n] f) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Function.iterate_succ_apply']
    obtain ⟨w,h,_⟩ := (p.next_step hs hc (p.iterate_pos hs hc hf n)).2
    exact ⟨w,h⟩

theorem iterate_coefficient (hs : 0 < s) (hc : 0 ≤ c) (hf : 0 ≤ f) (n i : ℕ) :
    ⟪p.basisReal i,(p.advance hs hc)^[n] f⟫_ℝ =
      ((1+s*(p.level i+c))^n)⁻¹ * ⟪p.basisReal i,f⟫_ℝ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',
      p.step_coefficient (p.next_step hs hc (p.iterate_pos hs hc hf n)) hs hc,
      ih,pow_succ,mul_inv_rev,← mul_assoc]

def euler (t c : ℝ) (n i : ℕ) := ((1+t/n*(p.level i+c))^n)⁻¹

theorem euler_bound (ht : 0 < t) (hc : 0 ≤ c) (n i : ℕ) :
    p.euler t c n i ∈ Set.Icc (0:ℝ) 1 := by
  have h := p.nonneg i
  exact ⟨by unfold euler; positivity,inv_le_one_of_one_le₀ (one_le_pow₀
    (le_add_of_nonneg_right (by positivity)))⟩

theorem euler_test (ht : 0 < t) (hc : 0 ≤ c) (hf : 0 ≤ f) (g : RealSpace N)
    (n : ℕ) (hn : 0 < n) :
    p.diagonalTest (p.euler t c n) f g =
      ⟪(p.advance (by positivity : 0 < t/n) hc)^[n] f,g⟫_ℝ :=
  p.diagonal_value _ (p.euler_bound ht hc n) (p.iterate_state _ _ hf n hn)
    (p.iterate_coefficient _ _ hf n) _

theorem euler_tendsto (ht : 0 < t) (hc : 0 ≤ c) (f g : RealSpace N) :
    Tendsto (fun n => p.diagonalTest (p.euler t c n) f g) atTop
      (𝓝 ⟪(p.heatExpansion ht (-c)).op f,g⟫_ℝ) := by
  have w (i : ℕ) : Tendsto (fun n => p.euler t c n i) atTop
      (𝓝 (exp (-t*(p.level i - -c)))) := by
    rw [neg_mul,exp_neg,sub_neg_eq_add]
    simp only [euler,div_mul_eq_mul_div]
    exact (tendsto_one_add_div_pow_exp _).inv₀ (exp_pos _).ne'
  rw [← ((p.heatExpansion ht (-c)).pairing f g).tsum_eq]
  exact tendsto_tsum_of_dominated_convergence (f := fun n i => p.euler t c n i * p.correlation f g i)
    (p.correlation_sum f g) (fun i => (w i).mul_const _)
    (Eventually.of_forall fun n i => p.correlation_bound (p.euler_bound ht hc n i) f g i)

theorem semigroup_order (h : p.FormOrder q c d) (ht : 0 < t) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf : 0 ≤ f) (hg : 0 ≤ g) :
    ⟪(q.heatExpansion ht (-d)).op g,f⟫_ℝ ≤ ⟪(p.heatExpansion ht (-c)).op g,f⟫_ℝ := by
  rw [(p.heatExpansion ht (-c)).symmetric g f,real_inner_comm _ g]
  refine le_of_tendsto_of_tendsto (q.euler_tendsto ht hd g f) (p.euler_tendsto ht hc f g) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [q.euler_test ht hd hg f n hn,p.euler_test ht hc hf g n hn,real_inner_comm f]
  exact p.iterate_order h (show 0 < t/n by positivity) hc hd hf hg n

end Problem
end KSVacuum.Physical
