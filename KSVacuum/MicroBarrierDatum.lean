import KSVacuum.MicroBarrierRelative
import KSVacuum.MicroBarrierInitial

/-!
# Weak initial data from a bounded action correction and vanishing transports
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

variable {I : Type} [Fintype I]

/-- The constants here can depend on the number of links. The unit-mass limit
will be taken before the link count is varied. -/
structure Datum (A : LinkField I) (R : ℝ) (E : Profile I) (b : ℕ → Profile I) : Prop where
  classical : ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ Y ∈ balls A R,
    |E s Y - sigma A Y/s| ≤ C*s
  bounded : ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ Y ∈ balls A R,
    ∀ j : ℕ, j ≤ 3 → |b j s Y| ≤ C
  vanishing : ∀ j : ℕ, j ≤ 3 →
    Tendsto (Function.uncurry (b j)) (𝓝[>] 0 ×ˢ 𝓝 A) (𝓝 0)

variable {A : LinkField I} {R a : ℝ} {E : Profile I} {b : ℕ → Profile I}
  (d : Datum A R E b)
include d

theorem Datum.correction (hR : 0 < R) :
    Tendsto (Function.uncurry (excess a A E b)) (𝓝[>] 0 ×ˢ 𝓝 A) (𝓝 0) := by
  let l := 𝓝[>] (0:ℝ) ×ˢ 𝓝 A
  obtain ⟨C,c⟩ := d.classical
  have h : Tendsto (fun x : ℝ × LinkField I => E x.1 x.2 - sigma A x.2 / x.1)
      l (𝓝 0) := by
    have u : Tendsto (fun x : ℝ × LinkField I => C*x.1) l (𝓝 0) := by
      have w : Tendsto Prod.fst l (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
      simpa only [mul_zero] using w.const_mul C
    refine squeeze_zero_norm' ?_ u
    filter_upwards [prod_mem_prod c (balls_nhds A hR)] with x hx
    rw [Real.norm_eq_abs]
    exact hx.1 x.2 hx.2
  have m (j : ℕ) (hj : j ∈ range 4) := (d.vanishing j (by
    rw [mem_range] at hj; omega)).const_mul (a^j)
  have r := (h.neg.div_const a).add (tendsto_finsetSum (range 4) m)
  simpa only [neg_zero,zero_div,mul_zero,sum_const_zero,add_zero,Function.uncurry,excess]
    using! r

theorem Datum.bound (ha : 0 < a) :
    ∃ K : ℝ, ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ Y ∈ balls A R, excess a A E b s Y ≤ K := by
  obtain ⟨C,c⟩ := d.classical
  obtain ⟨B,m⟩ := d.bounded
  refine ⟨|C|/a + ∑ j ∈ range 4, a^j * B,?_⟩
  filter_upwards [c,m,Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)] with s x y t
  intro Y hy
  have z : C*s ≤ |C| := (mul_le_mul_of_nonneg_right (le_abs_self C) t.1.le).trans
    (mul_le_of_le_one_right (abs_nonneg C) t.2.le)
  unfold excess
  exact add_le_add (div_le_div_of_nonneg_right ((neg_le_abs _).trans ((x Y hy).trans z)) ha.le)
    (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (y Y hy j (by rw [mem_range] at hj; omega))) (by positivity))

theorem Datum.initial (ha : 0 < a) (hR : 0 < R) (u : R ≤ π) {P : Profile I}
    (c : ∀ᶠ s in 𝓝[>] (0:ℝ), Continuous (P s))
    (local_eq : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ Y ∈ balls A R, P s Y = wkb a E b s Y) :
    Initial a R A P := by
  obtain ⟨B,m⟩ := d.bound ha
  refine ⟨c,relative a A E b,exp B * 2^Fintype.card I,
    relative_tendsto ha A E b (d.correction hR),?_⟩
  filter_upwards [m,local_eq,(positive_scale ha).eventually
    (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/32)),self_mem_nhdsWithin] with s v e z h
  intro Y hy
  refine ⟨?_,(relative_identity ha A Y E b h (z.2.le.trans (by norm_num))).trans (e Y hy).symm⟩
  rw [relative,abs_mul,abs_of_pos (exp_pos _),abs_prod]
  apply mul_le_mul (exp_le_exp.mpr (v Y hy)) _ (prod_nonneg (fun _ _ => abs_nonneg _))
    (exp_pos _).le
  rw [← card_univ,← prod_const]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ =>
    flatRatio_two z.1 z.2.le ((balls_iff.mp hy i).le.trans u)

end Barrier

end KSVacuum.Physical.PW.Micro
