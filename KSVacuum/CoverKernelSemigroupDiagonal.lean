import KSVacuum.CoverKernelSemigroupStrong

/-!
# Dominated convergence for diagonal multipliers using finite spin cutoffs
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro.Evolution
open Haar Tensor

variable {N m n : ℕ} (hn : 0 < N) {u v w : Hilbert N}

theorem coeff_sub (i : Multi N n) (v w : Hilbert N) :
    coeff i (v-w) = coeff i v - coeff i w := inner_sub_right _ _ _

theorem coeff_scale (i : Multi N n) (v : Hilbert N) (r : ℝ) :
    coeff i (r • v) = (r:ℂ) * coeff i v := by
  rw [show r • v = (r:ℂ) • v from (Complex.coe_smul _ _).symm,coeff,coeff,inner_smul_right]

include hn in
theorem diagonal_limit {f : ℕ → Hilbert N}
    (h : ∀ n, ∀ i : Multi N n, ∃ (a : ℕ → ℝ) (b : ℝ),
      (∀ k, 0 ≤ a k ∧ a k ≤ b) ∧ Tendsto a atTop (𝓝 b) ∧
      (∀ k, coeff i (f k) = (a k:ℂ)*coeff i v) ∧ coeff i w = (b:ℂ)*coeff i v) :
    Tendsto f atTop (𝓝 w) := by
  have t : Tendsto (fun k => w-f k) atTop (𝓝 0) := by
    apply strong_zero hn (v := w)
    · intro k n i
      obtain ⟨a,b,p,_,e,r⟩ := h n i
      rw [coeff_sub,e,r,← sub_mul,← Complex.ofReal_sub]
      exact compare_scalar (sub_nonneg.mpr (p k).2) (sub_le_self b (p k).1) _
    intro n i
    obtain ⟨a,b,_,s,e,r⟩ := h n i
    simp_rw [coeff_sub,e,r]
    simpa only [sub_self,Function.comp_def] using
      (((Complex.continuous_ofReal.tendsto b).comp s).mul_const (coeff i v)).const_sub
        ((b:ℂ) * coeff i v)
  rw [← tendsto_sub_nhds_zero_iff]
  simpa only [neg_sub,neg_zero] using t.neg

end KSVacuum.Physical.PW.Micro.Evolution
