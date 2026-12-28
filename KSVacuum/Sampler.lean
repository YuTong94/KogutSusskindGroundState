import KSVacuum.DigitLaw

/-!
# A finite sequential sampler with a recyclable work register

The list is in reverse preparation order. Conditional probabilities depend
on the sampled digits only through the decoded mean.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal InnerProductSpace
namespace KSVacuum.Initialization.Cells

variable {ι β : Type} [Fintype ι] [DecidableEq ι]
  {T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι} {l u w δ : ℝ}
  [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] (c : Cells β w)
  (h : Range T l u) (r : Law β → Law β)

def predict (s : Finset ι) (i : ι) : EuclideanSpace ℝ ι :=
  (h.regression (previous s) (EuclideanSpace.basisFun ι ℝ i)).exists.choose

omit [DecidableEq ι] in
theorem predictor (s : Finset ι) (i : ι) :
    Regression T (previous s) (EuclideanSpace.basisFun ι ℝ i) (predict h s i) :=
  (h.regression (previous s) (EuclideanSpace.basisFun ι ℝ i)).exists.choose_spec

def noise (s : Finset ι) (i : ι) :=
  (variance T (EuclideanSpace.basisFun ι ℝ i) (predict h s i)).toNNReal

omit [DecidableEq ι] in
theorem noise_lower {s : Finset ι} {i : ι} (hi : i ∉ s) :
    l ≤ (noise h s i : ℝ) :=
  ((predictor h s i).schur h ((EuclideanSpace.basisFun ι ℝ).norm_eq_one i)
    (next_perp hi)).1.trans (Real.le_coe_toNNReal _)

def step (s : Finset ι) (i : ι) (p : ι → β) (f : (ι → β) → ℝ) :=
  (r (c.digitLaw ⟪predict h s i,c.decoded s p⟫_ℝ (noise h s i))).test
    (fun b => f (Function.update p i b))

def sample : List ι → ((ι → β) → ℝ) → ℝ
  | [], f => f (fun _ => c.blank)
  | i :: js, f => sample js (fun p => c.step h r js.toFinset i p f)

def cost (d : ℕ) (l u w δ : ℝ) :=
  δ + 2 * (Real.sqrt (u/l) * (Real.sqrt d * w) / Real.sqrt l)

def supported (s : Finset ι) (f : (ι → β) → ℝ) : Prop :=
  (∀ p, |f p| ≤ 1) ∧ (∀ p, ∀ j ∈ s, ¬ c.ok (p j) → f p = 0)

theorem step_supported {s : Finset ι} {i : ι} {f : (ι → β) → ℝ} (hi : i ∉ s)
    (hf : c.supported (insert i s) f) :
    c.supported s (fun p => c.step h r s i p f) := by
  refine ⟨fun p => Law.test_bound _ (fun _ => hf.1 _),?_⟩
  intro p j hj hbad
  apply sum_eq_zero
  intro b _
  have n : j ≠ i := by rintro rfl; contradiction
  exact mul_eq_zero_of_right _ (hf.2 _ j (mem_insert_of_mem hj) (by simpa [n] using hbad))

omit [Fintype β] [MeasurableSingletonClass β] in
theorem predict_error {s : Finset ι} {i : ι} (hi : i ∉ s)
    (x : EuclideanSpace ℝ ι) (hg : c.good (c.read s x)) :
    |⟪predict h s i,c.decoded s (c.read s x)⟫_ℝ - ⟪predict h s i,x⟫_ℝ| ≤
      Real.sqrt (u/l) * (Real.sqrt (Fintype.card ι) * w) := by
  have k := predictor h s i
  have t := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
    (K := previous s) ⟨_,k.belongs⟩ x
  rw [abs_sub_comm,← t]
  apply (k.mean_change h ((EuclideanSpace.basisFun ι ℝ).norm_eq_one i) (next_perp hi)
    ((previous s).orthogonalProjectionOnto x).val _).trans
  exact mul_le_mul_of_nonneg_left (c.decoded_close s x hg) (by positivity)

end KSVacuum.Initialization.Cells
