import KSVacuum.PinSlope

/-!
# Strong right derivative of the magnetic half step on complex states
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro.Evolution
open Haar

open Scalar
variable {N : ℕ} (A : Scalar N) {v : Hilbert N} {t : ℝ}
variable {d : ℕ → ℝ} (h : ∀ k, 0 < d k) (hd : Tendsto d atTop (𝓝 0))

def weight (t : ℝ) : Scalar N :=
  ⟨fun U => exp (-t * A U),(continuous_const.mul A.continuous).rexp⟩

def kick (t : ℝ) := action (weight A t)

theorem weight_zero : weight A 0 = 1 := by
  ext U
  simp [weight]

theorem action_unit (v : Hilbert N) : action 1 v = v := by
  apply Lp.ext
  filter_upwards [value 1 v] with U e
  rw [e,one_apply,Complex.ofReal_one,one_mul]

theorem kick_norm (p : ∀ U, 0 ≤ A U) (ht : 0 < t) (v : Hilbert N) :
    ‖kick A t v‖ ≤ ‖v‖ := by
  refine (norm_bound (weight A t) v).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun U => ?_
  change ‖exp (-t * A U)‖ ≤ 1
  rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (p U)

theorem weight_derivative : HasDerivAt (weight A) (-A) 0 := by
  let g : C(ℝ × Config N,ℝ) := ⟨fun z => exp (-z.1 * A z.2) * -A z.2,
    ((continuous_fst.neg.mul (A.continuous.comp continuous_snd)).rexp.mul
      (A.continuous.comp continuous_snd).neg)⟩
  have e : g.curry 0 = -A := by ext U; simp [g]
  rw [← e]
  apply curve_lift g.curry.continuous
  intro U t
  simpa [weight,g] using! ((hasDerivAt_id' t).neg.mul_const (A U)).exp

theorem action_continuous : Continuous (fun z : Scalar N × Hilbert N => action z.1 z.2) :=
  ((bilinear N).continuous.comp continuous_fst).clm_apply continuous_snd

include hd in
theorem kick_zero {f : ℕ → Hilbert N} (s : Tendsto f atTop (𝓝 v)) :
    Tendsto (fun k => kick A (d k) (f k)) atTop (𝓝 v) := by
  have a := (weight_derivative A).continuousAt.tendsto.comp hd
  rw [weight_zero] at a
  have r := ((action_continuous (N := N)).tendsto _).comp (a.prodMk_nhds s)
  simpa only [Function.comp_def,action_unit,kick] using r

include h hd in
theorem kick_derivative (v : Hilbert N) :
    Tendsto (fun k => (d k)⁻¹ • (v - kick A (d k) v)) atTop (𝓝 (action A v)) := by
  have b : Tendsto d atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hd,Eventually.of_forall fun k => (h k).ne'⟩
  have a := ((weight_derivative A).tendsto_slope_zero.comp b).neg
  simp only [Function.comp_def,zero_add,weight_zero,← smul_neg,neg_sub,neg_neg] at a
  have r := ((action_continuous (N := N)).tendsto _).comp
    (a.prodMk_nhds (tendsto_const_nhds (x := v)))
  apply r.congr'
  exact Eventually.of_forall fun k => by
    dsimp only [Function.comp_def]
    rw [action_scale,show action (1-weight A (d k)) v = action 1 v - kick A (d k) v from
      DFunLike.congr_fun (map_sub (bilinear N) 1 (weight A (d k))) v,action_unit]

end KSVacuum.Physical.PW.Micro.Evolution
