import KSVacuum.SamplerStep

/-!
# Accumulated discretization and conditional list error

The test bound is dual to an ℓ¹ error on all non-tail cells. The error
budget is linear in dimension, independent of the number of grid strings.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal InnerProductSpace
namespace KSVacuum.Initialization.Cells

variable {ι β : Type} [Fintype ι] [DecidableEq ι]
  {T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι} {l u w δ : ℝ}
  [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] (c : Cells β w)
  (h : Range T l u) (r : Law β → Law β)

theorem sample_error (hδ : 0 ≤ δ) (hr : ∀ p, (r p).error p ≤ δ)
    {js : List ι} (hj : js.Nodup) {f : (ι → β) → ℝ} (hf : c.supported js.toFinset f) :
    |c.sample h r js f - ∫ x, f (c.read js.toFinset x) ∂normal T| ≤
      js.length * cost (Fintype.card ι) l u w δ := by
  induction js generalizing f with
  | nil =>
    have q (x : EuclideanSpace ℝ ι) : c.read ∅ x = fun _ => c.blank := by
      ext i
      simp [read]
    simp [sample,q]
  | cons i js ih =>
    rw [List.nodup_cons] at hj
    rw [List.toFinset_cons] at hf
    have hi : i ∉ js.toFinset := by simpa using hj.1
    have k := ih hj.2 (c.step_supported h r hi hf)
    rw [sample,List.toFinset_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add k (c.step_integral h r hδ hr hi hf))

theorem sample_all (hδ : 0 ≤ δ) (hr : ∀ p, (r p).error p ≤ δ)
    {f : (ι → β) → ℝ} (h1 : ∀ p, |f p| ≤ 1) (hf : ∀ p, ¬ c.good p → f p = 0) :
    |c.sample h r (univ.toList : List ι) f -
      ∫ x, f (fun i => c.digit (x i)) ∂normal T| ≤
      Fintype.card ι * cost (Fintype.card ι) l u w δ := by
  have hh : c.supported (univ.toList.toFinset) f :=
    ⟨h1,fun p j _ hbad => hf p (fun k => hbad (k j))⟩
  have q (x : EuclideanSpace ℝ ι) : c.read univ x = fun i => c.digit (x i) := by
    ext i
    simp [read]
  simpa [q] using c.sample_error h r hδ hr univ.nodup_toList hh

end KSVacuum.Initialization.Cells
