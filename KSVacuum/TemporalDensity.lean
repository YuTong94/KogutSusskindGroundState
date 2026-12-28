import KSVacuum.GaugeFubini

/-!
# Haar integration over one time step
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion Transfer Real Scalar
set_option maxHeartbeats 95000

variable {N m : ℕ} (p : Problem N m) {x u r t : ℝ}

namespace Projection

variable (hN : 2 ≤ N) (hm : 1 < m) (hx : 0 < x) (hu : 0 ≤ u)
local notation "P" => fullProblem hN hm hx hu
local notation "Q" => physicalProblem hN hm hx hu
local notation "τ" => Problem.pos (fullProblem hN hm hx hu)


def step (ht : 0 < t) (U V : Config N) (g : Gauge N) :=
  (P).density ht U (transform τ g V)

theorem pair_meas {X G : Type} [MeasurableSpace X] [MeasurableSpace G]
    {f : X → X → ℝ} {b : G → X → X}
    (a : Measurable (fun z : X × X => f z.1 z.2))
    (c : Measurable (fun z : G × X => b z.1 z.2)) :
    Measurable (fun z : (X × X) × G => f z.1.1 (b z.2 z.1.2)) := by
  exact a.comp ((measurable_fst.comp measurable_fst).prodMk
    (c.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))

theorem step_meas (ht : 0 < t) : Measurable (fun z : (Config N × Config N) × Gauge N =>
    step hN hm hx hu ht z.1.1 z.1.2 z.2) :=
  pair_meas (f := (P).density ht) (b := transform τ) ((P).density_measurable ht)
    (continuous_transform τ).measurable

theorem step_identity (ht : 0 < t) :
    ∀ᵐ U ∂law N, ∀ᵐ V ∂law N, Integrable (step hN hm hx hu ht U V) (temporal N) ∧
      (Q).density ht U V = ∫ g, step hN hm hx hu ht U V g ∂temporal N := by
  filter_upwards [rows hN hm hx hu ht,(Q).density_agrees ht,(P).density_agrees ht] with U r b p
  let v := (P).kernel ht U
  have k := (temporal_transform τ).integrable_comp_of_integrable
    ((Lp.memLp v).integrable (by norm_num))
  have a : MeasurePreserving Prod.swap ((law N).prod (temporal N))
      ((temporal N).prod (law N)) := ⟨measurable_swap,Measure.prod_swap⟩
  have e := (temporal_transform τ).quasiMeasurePreserving.ae p
  have l := Measure.ae_ae_of_ae_prod (a.quasiMeasurePreserving.ae e)
  filter_upwards [b,k.prod_left_ae,l,average_ae τ v] with V h hi hp he
  exact ⟨hi.congr (EventuallyEq.symm hp),h.trans ((congrArg (fun w : RealSpace N => w V) r).trans
    (he.trans (integral_congr_ae (EventuallyEq.symm hp))))⟩

theorem step_lintegral (ht : 0 < t) :
    ∀ᵐ z ∂(law N).prod (law N), ENNReal.ofReal ((Q).density ht z.1 z.2) =
      ∫⁻ g, ENNReal.ofReal (step hN hm hx hu ht z.1 z.2 g) ∂temporal N := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    ((Q).density_measurable ht).ennreal_ofReal
    (step_meas hN hm hx hu ht).ennreal_ofReal.lintegral_prod_right')).mpr
  filter_upwards [step_identity hN hm hx hu ht] with U k
  filter_upwards [k] with V b
  exact (congrArg ENNReal.ofReal b.2).trans (ofReal_integral_eq_lintegral_ofReal b.1
    (Eventually.of_forall fun g => ((P).density_range ht U (transform τ g V)).1))

end Projection
end KSVacuum.Physical
