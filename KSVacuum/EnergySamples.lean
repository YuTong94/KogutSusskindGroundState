import KSVacuum.MarginalLaw
import KSVacuum.AttemptBounds

/-!
# The law of one warm energy estimate

The ground probability is the mean squared overlap in the warm
ensemble. Include the flag failures and all the excited contributions
before drawing independent samples for the median.
-/

noncomputable section
open Finset
open scoped InnerProductSpace
namespace KSVacuum.Measurement.Spectrum

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
  {T : E →ₗ[ℂ] E} {a g B d ε : ℝ} {p : ℕ}
  (s : Spectrum ι T a g B) (w : Ensemble α E)

def population (x : E) (h : ‖x‖ = 1) : Law ι where
  weight i := weight (s.basis i) x
  nonneg _ := sq_nonneg _
  total := by
    simp only [weight,s.basis.sum_sq_norm_inner_right,h,one_pow]

def levels : Law ι := w.law.mixture fun i => s.population (w.state i) (w.unit i)

theorem levels_at (i : ι) : (s.levels w).weight i = w.overlap (s.basis i) := rfl

def samples (D : Detector β) (j : β) : Law β :=
  ((s.levels w).mixture (fun i => D.law (s.energy i))).includeFailures j w.flag_nonneg w.upper

theorem sample_lower (D : Detector β) (j : β)
    (h : 9/10 ≤ w.overlap (s.basis s.o)) (hd : D.Accurate a d) :
    147/250 ≤ (s.samples w D j).prob (fun i => |D.value i-a| ≤ d) := by
  let P := fun i => |D.value i-a| ≤ d
  let q := fun i => D.law (s.energy i)
  have a₀ : 49/50 ≤ (q s.o).prob P := by unfold q; rw [s.bottom]; exact hd
  have a₁ : 9/10 ≤ (s.levels w).weight s.o := h
  have a₂ : 9/10*(49/50) ≤ ((s.levels w).mixture q).prob P := by
    rw [Law.mixture_prob]
    exact (mul_le_mul a₁ a₀ (by norm_num) ((s.levels w).nonneg _)).trans
      ((s.levels w).atom s.o (fun i => (q i).prob_nonneg _))
  exact (by norm_num : (147:ℝ)/250 ≤ 2/3*(9/10*(49/50))).trans
    ((mul_le_mul w.lower a₂ (by norm_num) w.flag_nonneg).trans
      (Law.including_failures _ _ j w.flag_nonneg w.upper))

theorem sample_bound (D : Detector β) (j : β)
    (h : 9/10 ≤ w.overlap (s.basis s.o)) (hd : D.Accurate a d) :
    29/50 ≤ (s.samples w D j).prob (fun i => |D.value i-a| ≤ d) :=
  (by norm_num : (29:ℝ)/50 ≤ 147/250).trans (s.sample_lower w D j h hd)

theorem median_bound (D : Detector β) (j : β)
    (h : 9/10 ≤ w.overlap (s.basis s.o)) (hd : D.Accurate a d) (he : (1/2:ℝ)^p ≤ ε) :
    1-ε/100 ≤ ((s.samples w D j).iid (rounds p)).prob
      (fun r => |median p (D.value ∘ r)-a| ≤ d) :=
  median_estimate _ _ (s.sample_bound w D j h hd) he

theorem measured (x : E) (hx : ‖x‖ = 1) (r : Readout ι β) (P : β → Prop) :
    (⟪s.basis.repr x,r.filterBlock P (s.basis.repr x)⟫_ℂ).re =
      ((s.population x hx).mixture r.law).prob P := by
  rw [r.response,PiLp.inner_apply,Complex.re_sum,Law.mixture_prob,Law.mean]
  refine sum_congr rfl fun i _ => ?_
  rw [Quadrature.diagonal_at,← smul_eq_mul,inner_smul_right,inner_self_eq_norm_sq_to_K,
    Complex.re_ofReal_mul,s.basis.repr_apply_apply]
  change _ * ((‖⟪s.basis i,x⟫_ℂ‖:ℂ)^2).re = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re,mul_comm]
  rfl

end KSVacuum.Measurement.Spectrum
