import KSVacuum.MorseInverse

/-!
# The measurable inverse agrees locally with the smooth inverse
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian

variable {I : Type} [Fintype I] {f : (I → ℝ) → I → ℝ} {s : Set (I → ℝ)}
  {x : I → ℝ} {C R : ℝ} {r : WithTop ℕ∞}

theorem smooth_back (hs : s ∈ 𝓝 x) (inj : Set.InjOn f s)
    (h : ∀ y ∈ s, ∀ z ∈ s, ‖y-z‖ ≤ C*‖f y-f z‖)
    (hf : ContDiffAt ℝ r f x) (hr : 1 ≤ r) :
    ContDiffAt ℝ r (back f s) (f x) ∧ f '' s ∈ 𝓝 (f x) ∧
      ∃ L : (I → ℝ) ≃L[ℝ] (I → ℝ),
        fderiv ℝ f x = L ∧ fderiv ℝ (back f s) (f x) = L.symm := by
  have hn : r ≠ 0 := ne_of_gt (lt_of_lt_of_le (by simp) hr)
  obtain ⟨L,d⟩ := derivative_invertible hs h (hf.differentiableAt hn)
  have q := hf.hasStrictFDerivAt d hn
  have e : back f s =ᶠ[𝓝 (f x)] q.localInverse f L x := by
    apply q.localInverse_unique
    filter_upwards [hs] with y hy
    exact back_eq inj hy
  refine ⟨(hf.to_localInverse d hn).congr_of_eventuallyEq e,?_,L,d.fderiv,?_⟩
  · rw [← q.map_nhds_eq_of_equiv]
    exact image_mem_map hs
  rw [e.fderiv_eq]
  exact q.to_localInverse.hasFDerivAt.fderiv

end KSVacuum.Hessian
