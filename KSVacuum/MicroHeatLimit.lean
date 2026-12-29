import KSVacuum.MicroHeatDyadicRate

/-!
# Uniform convergence and continuity of the microscopic magnetic kernel
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Function (uncurry)

/-- Uniform convergence from a summable envelope of successive differences. -/
theorem uniform_by_increments {X : Type} (F : ℕ → X → ℝ)
    {u : ℕ → ℝ} (hu : Summable u) (h : ∀ n x, |F (n+1) x - F n x| ≤ u n) :
    TendstoUniformly F (fun x => limUnder atTop (fun n => F n x)) atTop := by
  let g := fun n x => F (n+1) x - F n x
  have q := tendstoUniformly_tsum_nat (f := g) hu
    (fun n x => by rw [Real.norm_eq_abs]; exact h n x)
  have b (x : X) (N : ℕ) : ∑ n ∈ range N, g n x = F N x - F 0 x :=
    sum_range_sub (fun k => F k x) N
  have e (x : X) : limUnder atTop (fun n => F n x) = (∑' n, g n x) + F 0 x := by
    apply Tendsto.limUnder_eq
    simpa only [b,sub_add_cancel] using (q.tendsto_at x).add_const (F 0 x)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp q ε hε] with n hn x
  have r := hn x
  rw [b,Real.dist_eq] at r
  rw [e,Real.dist_eq,show (∑' i, g i x) + F 0 x - F n x =
    (∑' i, g i x) - (F n x - F 0 x) by ring]
  exact r

variable {I : Type} [Fintype I] {V : LinkField I → ℝ} {a s K : ℝ}
  (ha : 0 < a) (hs : 0 < s) (small : 36*(a*s) ≤ 1)
  (v : Continuous V) (p : ∀ Z, 0 ≤ V Z)
  (lip : ∀ P Q, |V P - V Q| ≤ K * displacement P Q)
include ha hs small v p lip

theorem dyadic_limit :
    TendstoUniformly (fun n => uncurry (dyadicKernel a V n s))
      (uncurry (kernelLimit a s V)) atTop := by
  have d (P Q) : |V P - V Q| ≤ |K| * displacement P Q :=
    (lip P Q).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (displacement_nonneg _ _))
  have y : √(1/2:ℝ) < 1 := by rw [sqrt_lt (by norm_num) (by norm_num)]; norm_num
  have w := summable_geometric_of_lt_one (sqrt_nonneg _) y
  exact uniform_by_increments _ (w.mul_left
    (unitError I a |K| s * (upperRatio * heatScale (a*s)) ^ Fintype.card I))
    (fun n x => dyadic_bound ha hs small v p (abs_nonneg K) d n x.1 x.2)

theorem limit_continuous : Continuous (uncurry (kernelLimit a s V)) :=
  (dyadic_limit ha hs small v p lip).continuous
    (Eventually.of_forall (dyadic_continuous ha hs v)).frequently

end KSVacuum.Physical.PW.Micro
