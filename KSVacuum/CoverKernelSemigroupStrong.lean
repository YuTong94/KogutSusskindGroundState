import KSVacuum.CoverKernelSemigroupCut

/-!
# From convergence on every spin to convergence in product Haar L²
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro.Evolution
open Haar Tensor

variable {N m n : ℕ} (hn : 0 < N) {u v w : Hilbert N}
variable {f : ℕ → Hilbert N}

include hn

theorem projected_zero
    (h : ∀ n, ∀ i : Multi N n, Tendsto (fun k => coeff i (f k)) atTop (𝓝 0))
    (v : Hilbert N) (n : ℕ) :
    Tendsto (fun k => ⟪Poly.proj N n v,f k⟫_ℂ) atTop (𝓝 0) := by
  simp_rw [projection_pair hn]
  simpa only [mul_zero,sum_const_zero] using tendsto_finsetSum univ
    (fun i _ => (h n i).const_mul (conj (coeff i v)))

/-- The truncation of the fixed vector controls the error uniformly in
time. Only coefficient convergence on a single finite cutoff is needed
for each prescribed accuracy. -/
theorem strong_zero (c : ∀ k, Compared (f k) v)
    (h : ∀ n, ∀ i : Multi N n, Tendsto (fun k => coeff i (f k)) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n,hn'⟩ := (Metric.tendsto_atTop.mp (Poly.converges v) (ε/2) (half_pos hε))
  have b : ‖v - Poly.proj N n v‖ < ε/2 := by
    rw [← dist_eq_norm,dist_comm]
    exact hn' n le_rfl
  have t := (projected_zero hn h v n).re
  obtain ⟨k,hk⟩ := eventually_atTop.1 (t.eventually
    (gt_mem_nhds (show (0:ℂ).re < ε^2/2 from by change (0:ℝ) < _; positivity)))
  refine ⟨k,fun r u => ?_⟩
  rw [dist_zero_right]
  by_contra! p
  have a := (Complex.re_le_norm _).trans (norm_inner_le_norm (v - Poly.proj N n v) (f r))
  have e := a.trans (mul_le_mul_of_nonneg_right b.le (norm_nonneg _))
  rw [inner_sub_left,Complex.sub_re] at e
  have d : (⟪Poly.proj N n v,f r⟫_ℂ).re < ε^2/2 := hk r u
  nlinarith only [d,e,(c r).pair hn,mul_le_mul_of_nonneg_right p (norm_nonneg (f r)),
    mul_le_mul_of_nonneg_left p hε.le]

end KSVacuum.Physical.PW.Micro.Evolution
