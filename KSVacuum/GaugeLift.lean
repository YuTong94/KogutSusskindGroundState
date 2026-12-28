import KSVacuum.GaugeContinuity

/-!
# Lifting a gauge orbit to a scalar wave

Use one coordinate per site in the product Haar space. A matrix
coefficient of the gauge action becomes an ordinary function on this
space. Gauge differences give mean-zero functions.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace KSVacuum.Physical
open Haar Axis

variable {N : ℕ} (hn : 0 < N)

def readGauge (U : Config N) : Gauge N := fun s => U (s,x)

def liftGauge (g : Gauge N) : Config N := fun e => g e.1

def gaugeCoeff (e : Hilbert N) : Hilbert N →ₗ[ℂ] C(Config N,ℂ) where
  toFun v := ⟨fun U => ⟪e,pull hn (readGauge U) v⟫_ℂ,continuous_const.inner
    ((continuous_pull hn v).comp (show Continuous readGauge by unfold readGauge; fun_prop))⟩
  map_add' v w := by
    ext U
    change ⟪e,pull hn (readGauge U) (v+w)⟫_ℂ = _
    rw [map_add,inner_add_right]
    rfl
  map_smul' c v := by
    ext U
    change ⟪e,pull hn (readGauge U) (c • v)⟫_ℂ = _
    rw [map_smul,inner_smul_right]
    rfl

def coeffWave (e : Hilbert N) : Hilbert N →L[ℂ] Hilbert N :=
  (wave N).comp ((gaugeCoeff hn e).mkContinuous ‖e‖ (by
    intro v
    apply ((gaugeCoeff hn e v).norm_le (by positivity : 0 ≤ ‖e‖ * ‖v‖)).mpr
    intro U
    exact (norm_inner_le_norm e (pull hn (readGauge U) v)).trans
      (by rw [(pull hn _).norm_map])))

theorem coeff_value (e v : Hilbert N) :
    ∀ᵐ U ∂law N, coeffWave hn e v U = ⟪e,pull hn (readGauge U) v⟫_ℂ :=
  wave_value (gaugeCoeff hn e v)

theorem coeff_integral (e v : Hilbert N) :
    ⟪one N,coeffWave hn e v⟫_ℂ = ∫ U, gaugeCoeff hn e v U ∂law N := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [one_value N,coeff_value hn e v] with U a b
  rw [RCLike.inner_apply,a,map_one,mul_one,b]
  rfl

theorem gauge_difference_zero (g : Gauge N) (e w : Hilbert N) :
    ⟪one N,coeffWave hn e (pull hn g w-w)⟫_ℂ = 0 := by
  have k : MeasurePreserving (fun U => liftGauge g * U) (law N) (law N) :=
    measurePreserving_pi (fun _ => probability) (fun _ => probability)
      (fun i => measurePreserving_mul_left probability (liftGauge g i))
  have p : (∫ U, gaugeCoeff hn e w (liftGauge g * U) ∂law N) =
      ∫ U, gaugeCoeff hn e w U ∂law N := by
    have r := integral_map (μ := law N) k.measurable.aemeasurable
      (f := ⇑(gaugeCoeff hn e w)) (gaugeCoeff hn e w).continuous.aestronglyMeasurable
    rw [k.map_eq] at r
    exact r.symm
  rw [map_sub,inner_sub_right,sub_eq_zero,coeff_integral,coeff_integral,← p]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro U
  change ⟪e,pull hn (readGauge U) (pull hn g w)⟫_ℂ =
    ⟪e,pull hn (g*readGauge U) w⟫_ℂ
  rw [pull_mul]

theorem orthogonal_difference (g : Gauge N) (w : Hilbert N) :
    pull hn g w-w ∈ (invariant hn)ᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro z hz
  have k := (pull hn g).inner_map_map z w
  rw [hz g] at k
  rw [inner_sub_right,k,sub_self]

theorem coeff_zero (e : Hilbert N) {w : Hilbert N} (h : w ∈ (invariant hn)ᗮ) :
    ⟪one N,coeffWave hn e w⟫_ℂ = 0 := by
  let f := (innerSL ℂ (one N)).comp (coeffWave hn e)
  obtain ⟨z,hz⟩ := (InnerProductSpace.toDual ℂ (Hilbert N)).surjective f
  have k (y : Hilbert N) : ⟪z,y⟫_ℂ = ⟪one N,coeffWave hn e y⟫_ℂ :=
    DFunLike.congr_fun hz y
  rw [← k]
  refine (Submodule.mem_orthogonal _ _).mp h z ?_
  intro g
  apply ext_inner_right ℂ
  intro y
  let r := pull hn g⁻¹ y
  have a : pull hn g r = y := by
    unfold r
    rw [← pull_mul,inv_mul_cancel,pull_one]
  have b := gauge_difference_zero hn g e r
  rw [← k,inner_sub_right,sub_eq_zero,a] at b
  exact (show ⟪pull hn g z,y⟫_ℂ = ⟪z,r⟫_ℂ by
    conv_lhs => rw [← a]
    exact (pull hn g).inner_map_map _ _).trans b.symm

end KSVacuum.Physical
