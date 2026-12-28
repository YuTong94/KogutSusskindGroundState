import KSVacuum.RankingTrial

/-!
# Success of the candidate search

Only one candidate needs a lower bound on its unnormalized ground
weight. Other candidates may produce any subnormalized vectors.
We allow a perturbation in both joint probabilities per candidate.
-/

noncomputable section
open Finset
open scoped Classical
namespace KSVacuum.Measurement.Spectrum

variable {E ι α κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype ι] [Fintype α] [Fintype κ] [Nonempty κ]
  {T : E →ₗ[ℂ] E} {a g B d δ η z : ℝ} {p : ℕ}
  (s : Spectrum ι T a g B) (D : Detector α) (u : κ → E) (hu : ∀ j, ‖u j‖ ≤ 1)

def contest (p : ℕ) (u : κ → E) (hu : ∀ j, ‖u j‖ ≤ 1) (j : κ) :=
  s.ranking D p (u j) (hu j)

variable {β : Type} [Fintype β]

structure Close (v : E) (x : Trial α E) (y : Trial β E) (η : ℝ) : Prop where
  ground : ∀ θ, x.law.mean (x.ground v θ) - η ≤ y.law.mean (y.ground v θ)
  loss : ∀ θ, y.law.mean (y.loss v θ) ≤ x.law.mean (x.loss v θ) + η

omit [Nonempty κ] in
theorem exact_close (v : E) (x : Trial α E) : Close v x x 0 :=
  ⟨fun _ => (sub_zero _).le,fun _ => (add_zero _).symm.le⟩

theorem selected_bound (h : ∀ j, D.Accurate (s.energy j) d) (he : (1/2:ℝ)^p ≤ δ)
    (he' : δ ≤ 1) (hg : 2*d < g)
    (i : κ) (hz : z ≤ weight (s.basis s.o) (u i))
    (w : κ → Trial β E) (hw : ∀ j, Close (s.basis s.o) (s.contest D p u hu j) (w j) η) :
    z*(1-δ/100)-η-Fintype.card κ*(δ/100+η) ≤
      (Trial.records w).mean (Trial.jointWeight w (s.basis s.o)) := by
  apply le_trans _ (Trial.expected w (s.basis s.o) (a+d) (s.unit _) i)
  refine sub_le_sub ?_ ?_
  · apply le_trans _ ((hw i).ground _)
    exact sub_le_sub ((mul_le_mul_of_nonneg_right hz (by linarith)).trans
      (s.ranking_ground D h he _ (hu i))) le_rfl
  · apply le_trans (b := ∑ _j : κ, (δ/100+η))
    · exact sum_le_sum fun j _ => ((hw j).loss _).trans
        (add_le_add (s.ranking_loss D h he hg _ (hu j)) le_rfl)
    simp [mul_add]

theorem selected (h : ∀ j, D.Accurate (s.energy j) d) (he : (1/2:ℝ)^p ≤ δ)
    (he' : δ ≤ 1) (hg : 2*d < g)
    (i : κ) (hz : z ≤ weight (s.basis s.o) (u i))
    (budget : 9/10 ≤ z*(1-δ/100)-η-Fintype.card κ*(δ/100+η))
    (w : κ → Trial β E) (hw : ∀ j, Close (s.basis s.o) (s.contest D p u hu j) (w j) η) :
    ∃ hp : 2/3 ≤ Trial.flag w, 9/10 ≤ (Trial.chosen w hp).overlap (s.basis s.o) :=
  Trial.warm w _ (s.unit _) (budget.trans (s.selected_bound D u hu h he he' hg i hz w hw))

end KSVacuum.Measurement.Spectrum
