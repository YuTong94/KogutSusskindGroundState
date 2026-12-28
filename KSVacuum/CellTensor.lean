import KSVacuum.ResidualWaves

/-!
# Tensor columns in the common chart
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal KSVacuum.Haar InnerProductSpace
namespace KSVacuum.Atlas
open Initialization Initialization.Cells Haar
set_option maxRecDepth 6000

variable {S N : ℕ} (hn : 0 < N) (hS : 2 ≤ S) (hN : N ≤ S)

open Physical.Tensor
variable {d : ℝ}

variable {f g : Residual N → ℂ}

def flat (p : Clean N S) : Residual N → ℂ :=
  (region p).indicator (fun _ => (width S N : ℂ))

include hS in
theorem flat_meas (p : Clean N S) : Measurable (flat p) :=
  measurable_const.indicator (region_meas hS p)

theorem product_pixels (p : Clean N S) (x : Residual N) :
    ∏ i, pixel (p i) (group x i) = flat p x := by
  by_cases hx : x ∈ region p
  · rw [flat,indicator_of_mem hx]
    have t (i : Free N) : pixel (p i) (group x i) = (weight S : ℂ) :=
      indicator_of_mem (s := cell (p i)) (hx i) _
    simp [t,width]
  rw [flat,indicator_of_notMem hx]
  unfold region at hx
  simp only [mem_ofPred_eq,not_forall] at hx
  obtain ⟨i,hi⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)

theorem product_wrap (d : ℝ) (p : Clean N S) (U : Free N → SU2) :
    ∏ i, wrap d (pixel (p i)) (U i) = wrapAll d (flat p) U := by
  by_cases hu : U ∈ chart d N
  · rw [wrapAll,indicator_of_mem hu,localWave,← product_pixels,normalizeAt]
    have t (i : Free N) : wrap d (pixel (p i)) (U i) =
        (Real.sqrt (haarJac d (angle (U i))))⁻¹ • pixel (p i) (group (logArray U) i) :=
      indicator_of_mem (hu i (mem_univ _)) _
    simp only [t,Complex.real_smul,Finset.prod_mul_distrib,Complex.ofReal_prod]
  rw [wrapAll,indicator_of_notMem hu]
  simp only [chart,Set.mem_univ_pi,not_forall] at hu
  obtain ⟨i,hi⟩ := hu
  exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)

namespace LinkBox
variable (h : LinkBox d)

theorem cellMap_basis (hd : reach S < d) (p : Cell S) :
    h.cellMap hS hd (EuclideanSpace.basisFun (Cell S) ℂ p) = h.state p := by
  change ∑ i, (EuclideanSpace.basisFun (Cell S) ℂ p) i • h.state i = _
  simp [EuclideanSpace.basisFun_apply,PiLp.single_apply]

theorem column_ae (hd : reach S < d) (p : Clean N S) :
    ⇑(column (fun _ => h.cellMap hS hd) p) =ᵐ[Haar.product probability (Free N)] wrapAll d (flat p) := by
  simp only [column,h.cellMap_basis hS hd]
  have t (i : Free N) : ∀ᵐ U ∂Haar.product probability (Free N),
      h.state (p i) (U i) = wrap d (pixel (p i)) (U i) :=
    (measurePreserving_eval (fun _ : Free N => probability) i).quasiMeasurePreserving.ae_eq_comp
      (h.state_ae _)
  filter_upwards [tensor_ae (fun i => h.state (p i)),ae_all_iff.mpr t] with U a b
  rw [a,← product_wrap]
  exact Finset.prod_congr rfl fun i _ => b i

theorem column_pair (hd : reach S < d) (p : Clean N S) (hf : Measurable f)
    (hi : IntegrableOn (fun x => ‖f x‖^2) (domain d N)) :
    ⟪column (fun _ => h.cellMap hS hd) p,h.transport hf hi⟫_ℂ =
      (width S N : ℂ) * ∫ x in region p, f x := by
  have t : (∫ x in domain d N, ⟪flat p x,f x⟫_ℂ) =
      (width S N : ℂ) * ∫ x in region p, f x := by
    have e : (fun x => ⟪flat p x,f x⟫_ℂ) =
        (region p).indicator (fun x => (width S N : ℂ) * f x) := by
      funext x
      by_cases hx : x ∈ region p <;> simp [flat,hx,RCLike.inner_apply,mul_comm]
    rw [e,integral_indicator (region_meas hS p),Measure.restrict_restrict (region_meas hS p),
      inter_eq_left.mpr (region_sub hS hd p),integral_const_mul]
  rw [L2.inner_def,← t,← h.wrapAll_inner (flat_meas hS p) hf]
  apply integral_congr_ae
  filter_upwards [h.column_ae hS hd p,h.transport_ae hf hi] with u a b
  rw [a,b]

end LinkBox
end KSVacuum.Atlas
