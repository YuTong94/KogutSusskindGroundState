import KSVacuum.ProjectedHeat

/-!
# Identification of the projected heat rows almost everywhere
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion Transfer Real Scalar
set_option maxHeartbeats 180000

variable {N m : ℕ} (p : Problem N m) {x u r t : ℝ}


open Transfer.Expansion
variable (hn : 0 < N)

theorem temporal_transform :
    MeasurePreserving (fun z : Gauge N × Config N => transform hn z.1 z.2)
      ((temporal N).prod (law N)) (law N) := by
  have k : MeasurePreserving (fun z : Gauge N × Config N => (z.1,transform hn z.1 z.2))
      ((temporal N).prod (law N)) ((temporal N).prod (law N)) :=
    Haar.fiber (continuous_transform hn).measurable (transform_preserves hn)
  exact measurePreserving_snd.comp k

theorem average_ae (v : RealSpace N) : ∀ᵐ U ∂law N,
    avgReal hn v U = ∫ g, v (transform hn g U) ∂temporal N := by
  let F := fun g U => v (transform hn g U)
  have k : Integrable (Function.uncurry F) ((temporal N).prod (law N)) :=
    (temporal_transform hn).integrable_comp_of_integrable ((Lp.memLp v).integrable (by norm_num))
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (f := ⇑(avgReal hn v)) (g := fun U => ∫ g, F g U ∂temporal N)
    (fun _ _ _ => ((Lp.memLp _).integrable (by norm_num)).integrableOn)
    (fun _ _ _ => k.integral_prod_right.integrableOn)
  intro B hB _
  rw [← integral_integral_swap (f := F) (k.mono_measure
    (Measure.prod_mono le_rfl Measure.restrict_le_self)),← test_mark hB,real_inner_comm,
    avgReal_pair_integral]
  apply integral_congr_ae
  exact Eventually.of_forall fun g => by
    dsimp only
    rw [real_inner_comm,test_mark]
    exact setIntegral_congr_ae hB ((realPull_value hn g v).mono
      (fun _ e _ => e))


namespace Projection

variable (hN : 2 ≤ N) (hm : 1 < m) (hx : 0 < x) (hu : 0 ≤ u)
local notation "P" => fullProblem hN hm hx hu
local notation "Q" => physicalProblem hN hm hx hu
local notation "τ" => Problem.pos (fullProblem hN hm hx hu)


theorem rows (ht : 0 < t) : ∀ᵐ U ∂law N,
    (Q).kernel ht U = avgReal τ ((P).kernel ht U) := by
  let : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (RealSpace N) := Lp.SecondCountableTopology
  obtain ⟨f,hf⟩ := TopologicalSpace.exists_dense_seq (RealSpace N)
  have k (i : ℕ) : ∀ᵐ U ∂law N, ⟪(Q).kernel ht U,f i⟫_ℝ =
      ⟪avgReal τ ((P).kernel ht U),f i⟫_ℝ := by
    have e := heat_average hN hm hx hu ht (f i)
    filter_upwards [((Q).heatExpansion ht 0).action (f i),
        ((P).heatExpansion ht 0).action (avgReal τ (f i))] with U b c
    exact b.symm.trans ((congrArg (fun v : RealSpace N => v U) e).trans
      (c.trans (avgReal_symm τ _ _).symm))
  filter_upwards [ae_all_iff.mpr k] with U h
  let v := (Q).kernel ht U
  let w := avgReal τ ((P).kernel ht U)
  have e : (fun z => ⟪v,z⟫_ℝ) = fun z => ⟪w,z⟫_ℝ :=
    hf.equalizer (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
      (funext h)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  exact (inner_sub_left v w (v-w)).trans (sub_eq_zero.mpr (congrFun e _))

end Projection
end KSVacuum.Physical
