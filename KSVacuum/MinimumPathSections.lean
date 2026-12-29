import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Taylor series with only the spatial arguments varied
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.MinimumPath

open Set ContinuousMultilinearMap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set E} {F : E → ℝ → ℝ} {C : ℕ → ℝ} {x : E} {t : ℝ} {r : ℕ}
  (o : IsOpen S) (a : x ∈ S) (b : t ∈ Set.Ioo (0:ℝ) 1)
  (u : ∀ y ∈ S, ∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ n : ℕ, ContDiffAt ℝ n F.uncurry (y,s))
  (v : ∀ y ∈ S, ∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ n : ℕ, ‖iteratedFDeriv ℝ n (fun z => F z s) y‖ ≤ C n)

def series (S : Set E) (F : E → ℝ → ℝ) (x : E) (t : ℝ) : FormalMultilinearSeries ℝ E ℝ :=
  fun i => (ftaylorSeriesWithin ℝ F.uncurry (S ×ˢ Set.Ioo (0:ℝ) 1) (x,t) i).compContinuousLinearMap
    (fun _ => ContinuousLinearMap.inl ℝ E ℝ)

include o u

theorem joint_series (r : ℕ) :
    HasFTaylorSeriesUpToOn r F.uncurry (ftaylorSeriesWithin ℝ F.uncurry (S ×ˢ Set.Ioo (0:ℝ) 1))
      (S ×ˢ Set.Ioo (0:ℝ) 1) := by
  apply ContDiffOn.ftaylorSeriesWithin _ (o.prod isOpen_Ioo).uniqueDiffOn
  rintro ⟨y,s⟩ ⟨hy,hs⟩
  exact (u y hy s hs r).contDiffWithinAt

include b in
theorem section_series (r : ℕ) :
    HasFTaylorSeriesUpToOn r (fun z => F z t) (fun z => series S F z t) S := by
  let g : E →ᴬ[ℝ] E × ℝ :=
    { toFun := fun z => (z,t)
      linear := LinearMap.inl ℝ E ℝ
      map_vadd' h z := by simp
      cont := by fun_prop }
  apply ((joint_series o u r).comp_continuousAffineMap g).mono
  exact fun _ hy => ⟨hy,b⟩

include a

include b in
theorem section_eq (r : ℕ) :
    series S F x t r = iteratedFDeriv ℝ r (fun z => F z t) x := by
  have e := (section_series o b u r).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (m := r) le_rfl o.uniqueDiffOn a
  rwa [iteratedFDerivWithin_of_isOpen _ o a] at e

theorem section_cont (r : ℕ) :
    ContinuousOn (fun t => series S F x t r) (Set.Ioo (0:ℝ) 1) := by
  apply Continuous.comp_continuousOn (g := compContinuousLinearMapL _) (by fun_prop)
    (f := fun t => ftaylorSeriesWithin ℝ F.uncurry (S ×ˢ Set.Ioo (0:ℝ) 1) (x,t) r)
  apply ((joint_series o u r).cont r le_rfl).comp (by fun_prop)
  exact fun _ h => ⟨a,h⟩

end KSVacuum.MinimumPath
