import KSVacuum.SymbolMoments

/-!
# Lifting a smooth curve depending on compact parameters to the sup norm
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion

variable {N m : ℕ} {hn : 0 < N} {hm : 1 < m} {j : Sector}
open Scalar


theorem curve_lift {F : ℝ → Scalar N} {G : ℝ → Scalar N}
    (hg : Continuous G) (h : ∀ U t, HasDerivAt (fun s => F s U) (G t U) t) :
    HasDerivAt F (G 0) 0 := by
  have e : F = fun t => F 0 + ∫ u in (0:ℝ)..t, G u := by
    funext t
    ext U
    let e := ContinuousMap.evalCLM ℝ (M := ℝ) U
    have b := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => F s U) (f' := fun s => G s U) (a := 0) (b := t) (fun u _ => h U u)
      ((e.continuous.comp hg).intervalIntegrable _ _)
    change F t U = F 0 U + e (∫ u in (0:ℝ)..t, G u)
    rw [← e.intervalIntegral_comp_comm (hg.intervalIntegrable _ _)]
    exact (show F t U = F 0 U + ∫ u in (0:ℝ)..t, G u U by rw [b]; ring)
  rw [e]
  exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 0)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add _

theorem scalar_reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × E → ℝ} (hf : ContDiff ℝ 4 F)
    {u : Config N → E} (hu : Continuous u)
    (f : ℝ → Scalar N) (h : ∀ t U, f t U = F (t,u U)) :
    ∃ g, HasDerivAt f g 0 := by
  let G : C(ℝ × Config N,ℝ) :=
    ⟨fun z => fderiv ℝ F (z.1,u z.2) (1,0),
      ((hf.continuous_fderiv (by norm_num)).comp
        (continuous_fst.prodMk (hu.comp continuous_snd))).clm_apply continuous_const⟩
  refine ⟨G.curry 0,curve_lift G.curry.continuous ?_⟩
  intro U t
  simp_rw [h]
  exact ((hf.differentiable (by norm_num)) (t,u U)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ (u U)))

end KSVacuum.Physical
