import KSVacuum.Occupations
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Dropping a symmetry restriction on the oscillator spectrum

Compare the trace directly by Parseval and Bessel. This works when
the restricted eigenvectors are arbitrary linear combinations within
degenerate energy eigenspaces. There is no need to select distinct
occupation labels for them.
-/

noncomputable section
open Finset Filter Real
namespace KSVacuum.Oscillator
variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {e c t : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {S : HeatSpectrum}

theorem excitation_nonneg (hw : ∀ i, 0 ≤ w i) (n : ι → ℕ) :
    0 ≤ excitation w n :=
  sum_nonneg fun i _ => mul_nonneg (by positivity) (hw i)

@[simp] theorem excitation_zero (w : ι → ℝ) : excitation w 0 = 0 := by simp [excitation]

theorem excitation_lower (hc : 0 ≤ c) (hw : ∀ i, c ≤ w i) {n : ι → ℕ} (hn : n ≠ 0) :
    c ≤ excitation w n := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hi' : (1:ℝ) ≤ n i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
  unfold excitation
  exact ((hw i).trans (le_mul_of_one_le_left (hc.trans (hw i)) hi')).trans
    (single_le_sum (f := fun j => (n j:ℝ)*w j) (fun j _ =>
      mul_nonneg (by positivity) (hc.trans (hw j))) (mem_univ i))

structure Sector (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : HeatSpectrum) (w : ι → ℝ) (e : ℝ) where
  b : HilbertBasis (ι → ℕ) ℂ E
  v : ℕ → E
  orth : Orthonormal ℂ v
  eigen : ∀ j n, inner ℂ (v j) (b n) ≠ 0 → S.level j = e + excitation w n
  vacuum : ∃ j, inner ℂ (v j) (b 0) ≠ 0

namespace Sector
variable (p : Sector E S w e)

theorem row (j : ℕ) : HasSum (fun n => ‖inner ℂ (p.v j) (p.b n)‖^2) 1 := by
  have h := p.b.hasSum_norm_inner_sq (p.v j)
  rw [p.orth.norm_eq_one,one_pow] at h
  exact h.congr_fun (fun _ => congrArg (fun z : ℝ => z^2) (norm_inner_symm _ _))

include p in
theorem ground (hw : ∀ i, 0 ≤ w i) : S.level 0 = e := by
  have h : ∃ n, inner ℂ (p.v 0) (p.b n) ≠ 0 := by
    by_contra! he
    have h := (p.row 0).tsum_eq
    simp [he] at h
  obtain ⟨n,hn⟩ := h
  obtain ⟨j,hj⟩ := p.vacuum
  have e₁ := p.eigen j 0 hj
  rw [excitation_zero,add_zero] at e₁
  exact le_antisymm ((S.ordered (Nat.zero_le j)).trans_eq e₁)
    ((le_add_of_nonneg_right (excitation_nonneg hw n)).trans_eq (p.eigen 0 n hn).symm)

include p in
theorem gap (hc : 0 < c) (hw : ∀ i, c ≤ w i) : c ≤ S.gap := by
  have he := p.ground (fun i => hc.le.trans (hw i))
  by_contra! hl
  change S.level 1 - S.level 0 < c at hl
  have h (j : ℕ) (hj : j ≤ 1) : ‖inner ℂ (p.v j) (p.b 0)‖^2 = 1 := by
    rw [← (p.row j).tsum_eq]
    symm
    refine tsum_eq_single 0 fun n hn => ?_
    by_cases h : inner ℂ (p.v j) (p.b n) = 0
    · simp [h]
    linarith [S.ordered hj,p.eigen j n h,excitation_lower hc.le hw hn]
  have k := p.orth.sum_inner_products_le (s := {0,1}) (p.b 0)
  rw [sum_insert (by simp),sum_singleton,h 0 (by decide),h 1 le_rfl,
    p.b.orthonormal.norm_eq_one] at k
  norm_num at k

include p in
theorem trace_bound (hw : ∀ i, 0 < w i) (ht : 0 < t) :
    S.Q t ≤ partition w t := by
  have he := p.ground (fun i => (hw i).le)
  have h (j : ℕ) : HasSum (fun n => exp (-t*excitation w n) *
      ‖inner ℂ (p.v j) (p.b n)‖^2) (exp (-t*(S.level j-S.level 0))) := by
    have k := (p.row j).mul_left (exp (-t*(S.level j-S.level 0)))
    rw [mul_one] at k
    apply k.congr_fun
    intro n
    by_cases hk : inner ℂ (p.v j) (p.b n) = 0
    · simp [hk]
    rw [p.eigen _ _ hk,he,add_sub_cancel_left]
  have H (s : Finset ℕ) :
      (∑ j ∈ s, exp (-t*(S.level j-S.level 0))) ≤ partition w t := by
    apply hasSum_le _ (hasSum_sum (fun j _ => h j)) (occupation_sum hw ht)
    intro n
    rw [← mul_sum]
    exact mul_le_of_le_one_right (exp_pos _).le (by
      simpa only [p.b.orthonormal.norm_eq_one,one_pow] using
        p.orth.sum_inner_products_le (s := s) (p.b n))
  exact le_of_tendsto (S.summable_shift ht).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun n => H (range n))

end Sector
end KSVacuum.Oscillator
