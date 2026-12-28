import KSVacuum.Hamiltonian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Bounded real multiplication on complex L²

In particular, the multiplier has the same norm ceiling under a
compression to any finite spin space.
-/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace KSVacuum

structure Multiplier (Ω : Type*) [MeasurableSpace Ω] (B : ℝ) where
  f : Ω → ℝ
  measurable : Measurable f
  bound : ∀ z, |f z| ≤ B

namespace Multiplier
variable {Ω : Type*} [MeasurableSpace Ω] {B : ℝ} (w : Multiplier Ω B)
  {μ : Measure Ω} (v : Lp ℂ 2 μ)

theorem point (z : Ω) : ‖(w.f z:ℂ) * v z‖ ≤ B*‖v z‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (w.bound z) (norm_nonneg _)

theorem mem : MemLp (fun z => (w.f z:ℂ) * v z) 2 μ :=
  (Lp.memLp v).of_le_mul
    ((Complex.continuous_ofReal.measurable.comp w.measurable).aestronglyMeasurable.mul
      (Lp.memLp v).aestronglyMeasurable) (Eventually.of_forall (w.point v))

def act : Lp ℂ 2 μ := (w.mem v).toLp _

theorem value : ⇑(w.act v) =ᵐ[μ] fun z => (w.f z:ℂ) * v z := (w.mem v).coeFn_toLp

def linear (μ : Measure Ω) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := w.act
  map_add' v u := by
    apply Lp.ext
    filter_upwards [w.value (v+u),w.value v,w.value u,Lp.coeFn_add v u,
      Lp.coeFn_add (w.act v) (w.act u)] with z he hv hu hk hl
    rw [he,hl,Pi.add_apply,hv,hu,hk,Pi.add_apply,mul_add]
  map_smul' c v := by
    apply Lp.ext
    change ⇑(w.act (c • v)) =ᵐ[μ] ⇑(c • w.act v)
    filter_upwards [w.value (c • v),w.value v,Lp.coeFn_smul c v,
      Lp.coeFn_smul c (w.act v)] with z he hv hk hl
    rw [he,hl,Pi.smul_apply,hv,hk,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem bounded : ‖w.linear μ v‖ ≤ B*‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [w.value v] with z hz
  change ‖w.act v z‖ ≤ _
  rw [hz]
  exact w.point v z

def op (μ : Measure Ω) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (w.linear μ).mkContinuous B w.bounded

theorem norm_bound (μ : Measure Ω) (hB : 0 ≤ B) : ‖w.op μ‖ ≤ B :=
  ContinuousLinearMap.opNorm_le_bound _ hB w.bounded

theorem symmetric (μ : Measure Ω) : (w.op μ).toLinearMap.IsSymmetric := by
  intro v u
  change ⟪w.act v,u⟫_ℂ = ⟪v,w.act u⟫_ℂ
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [w.value v,w.value u] with z hv hu
  rw [hv,hu,← smul_eq_mul,← smul_eq_mul,inner_smul_left,inner_smul_right,Complex.conj_ofReal]

theorem quadratic :
    ⟪v,w.op μ v⟫_ℂ = ((∫ z, w.f z * ‖v z‖^2 ∂μ : ℝ) : ℂ) := by
  change ⟪v,w.act v⟫_ℂ = _
  rw [L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [w.value v] with z hv
  rw [hv,← smul_eq_mul,inner_smul_right,inner_self_eq_norm_sq_to_K]
  simp

end Multiplier
end KSVacuum
