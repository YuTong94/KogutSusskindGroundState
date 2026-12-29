import KSVacuum.MorseBack
import KSVacuum.QuadraticDensity
import KSVacuum.RectStarLogDet

/-!
# Interior value and differentiability of the same logarithmic density used in substitution
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Hessian

variable {I : Type} [Fintype I] {f : (I → ℝ) → I → ℝ} {s : Set (I → ℝ)}
  {x : I → ℝ} {C R : ℝ} {r : WithTop ℕ∞}

omit [Fintype I] in
theorem det_equiv_ne (L : (I → ℝ) ≃L[ℝ] (I → ℝ)) :
    (L : (I → ℝ) →L[ℝ] (I → ℝ)).det ≠ 0 := by
  change L.toLinearEquiv.toLinearMap.det ≠ 0
  rw [← LinearEquiv.coe_det]
  exact Units.ne_zero _

theorem jacobian_value (hs : s ∈ 𝓝 x) (inj : Set.InjOn f s)
    (h : ∀ y ∈ s, ∀ z ∈ s, ‖y-z‖ ≤ C*‖f y-f z‖)
    (hf : ContDiffAt ℝ r f x) (hr : 1 ≤ r) :
    jacobian f s (f x) = |(fderiv ℝ f x).det|⁻¹ ∧ (fderiv ℝ f x).det ≠ 0 := by
  obtain ⟨_,g,L,d,e⟩ := smooth_back hs inj h hf hr
  rw [jacobian,fderivWithin_of_mem_nhds g,e,d,ContinuousLinearEquiv.det_coe_symm,abs_inv]
  exact ⟨rfl,det_equiv_ne L⟩

theorem transformed_value (A : (I → ℝ) → ℝ) (hs : closedBall 0 R ∈ 𝓝 x)
    (inj : Set.InjOn f (closedBall 0 R))
    (h : ∀ y ∈ closedBall 0 R, ∀ z ∈ closedBall 0 R, ‖y-z‖ ≤ C*‖f y-f z‖)
    (hf : ContDiffAt ℝ r f x) (hr : 1 ≤ r) :
    transformed A f R (f x) = A x + log |(fderiv ℝ f x).det| := by
  rw [transformed,back_eq inj (mem_of_mem_nhds hs),(jacobian_value hs inj h hf hr).1,
    log_inv,sub_neg_eq_add]

theorem transformed_smooth {A : (I → ℝ) → ℝ} (hs : closedBall 0 R ∈ 𝓝 x)
    (inj : Set.InjOn f (closedBall 0 R))
    (h : ∀ y ∈ closedBall 0 R, ∀ z ∈ closedBall 0 R, ‖y-z‖ ≤ C*‖f y-f z‖)
    (hf : ContDiffAt ℝ (r+1) f x) (ha : ContDiffAt ℝ r A x) :
    ContDiffAt ℝ r (transformed A f R) (f x) := by
  obtain ⟨q,g,L,_,e⟩ := smooth_back hs inj h hf (le_add_self)
  have b := back_eq inj (mem_of_mem_nhds hs)
  have a : ContDiffAt ℝ r A (back f (closedBall 0 R) (f x)) := b.symm ▸ ha
  apply (a.comp _ (q.of_le le_self_add)).sub
  have det := Haar.Forest.Rect.StarBlock.contDiff_det (q.fderiv_right (m := r) le_rfl)
  have ne : (fderiv ℝ (back f (closedBall 0 R)) (f x)).det ≠ 0 := by
    rw [e]
    exact det_equiv_ne _
  apply (det.log ne).congr_of_eventuallyEq
  filter_upwards [eventually_eventually_nhds.mpr g] with w hw
  change f '' closedBall 0 R ∈ 𝓝 w at hw
  simp only [jacobian,fderivWithin_of_mem_nhds hw,log_abs]

end KSVacuum.Hessian
