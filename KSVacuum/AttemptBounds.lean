import KSVacuum.WarmEnsemble
import KSVacuum.SpectralFilter

/-!
# One attempt and the accuracy of its measurement record

The success bound is averaged over the whole warm ensemble before
conditioning. Thus even a component orthogonal to the ground is
permitted in the ensemble.
-/

noncomputable section
namespace KSVacuum.Measurement.Ensemble

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {α : Type} [Fintype α] {v : E} {ε : ℝ} {A : E →L[ℂ] E}
  (w : Ensemble α E) (D : Effect E)

theorem attempt_bounds (he : ε ≤ 1) (hv : ‖v‖ = 1) (h : 9/10 ≤ w.overlap v)
    (c : ‖A‖ ≤ 1) (hA : ‖A - Adiabatic.line v‖ ≤ ε/50) :
    1/2 ≤ (w.attempt D A c).pass ∧
    |(w.attempt D A c).joint-D.value v*(w.attempt D A c).pass| ≤ 4*(ε/50) := by
  have k (i : α) := effect_estimate D hv (w.unit i) c hA
  have l := w.law.mean_mono (fun i => (k i).1)
  rw [Law.mean_sub,Law.mean_const] at l
  unfold overlap at h
  constructor
  · have p : 3/4 ≤ w.law.mean (fun i => ‖A (w.state i)‖^2) := by linarith only [he,h,l]
    exact (by norm_num : (1:ℝ)/2 ≤ 2/3*(3/4)).trans
      (mul_le_mul w.lower p (by norm_num) w.flag_nonneg)
  have b := w.law.mean_diff (fun i => (k i).2)
  rw [Law.scale] at b
  simp only [attempt]
  rw [mul_left_comm (D.value v),← mul_sub,abs_mul,abs_of_nonneg w.flag_nonneg]
  exact (mul_le_of_le_one_left (abs_nonneg _) w.upper).trans b

theorem conditional_filter {β : Type} [Fintype β] (q : Law β) (P : β → Prop)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hv : ‖v‖ = 1) (h : 9/10 ≤ w.overlap v)
    (k : 1-ε/100 ≤ q.prob P) (G : β → E →L[ℂ] E)
    (c : ∀ i, ‖G i‖ ≤ 1) (hG : ∀ i, P i → ‖G i - Adiabatic.line v‖ ≤ ε/50) :
    let r := Report.average q (fun i => (w.attempt D (G i) (c i)).retry)
    2/3 ≤ r.pass ∧ |r.conditional - D.value v| ≤ ε/4 :=
  Report.final_report q (fun i => w.attempt D (G i) (c i)) he he' (D.range v).1
    ((D.range v).2.trans_eq (by rw [hv,one_pow])) k
    (fun i hi => w.attempt_bounds D he' hv h (c i) (hG i hi))

end KSVacuum.Measurement.Ensemble
