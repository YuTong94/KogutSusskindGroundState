import KSVacuum.HeatSlope

/-!
# The bounded part of the infinitesimal evolution
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion

variable {N m : ℕ} {hn : 0 < N} {hm : 1 < m} {j : Sector}
open Scalar


theorem Scalar.onReal_one (v : RealSpace N) : onReal 1 v = v := by
  apply Lp.ext
  filter_upwards [real_value_at 1 v] with U h
  rw [h]
  exact one_mul _

theorem Scalar.scale_real (f : Scalar N) (c : ℝ) (v : RealSpace N) :
    onReal (c • f) v = c • onReal f v := by
  apply real_injective
  rw [real_action,map_smul,real_action,action_scale]

theorem Scalar.real_sub (f g : Scalar N) (v : RealSpace N) :
    onReal (f - g) v = onReal f v - onReal g v := by
  apply real_injective
  rw [real_action,map_sub,real_action,real_action]
  exact DFunLike.congr_fun (map_sub (bilinear N) f g) (includeReal N v)

theorem Scalar.real_continuous :
    Continuous (fun z : Scalar N × RealSpace N => onReal z.1 z.2) :=
  (realPart N).continuous.comp (((bilinear N).continuous.comp continuous_fst).clm_apply
    ((includeReal N).continuous.comp continuous_snd))

namespace Problem
variable (p : Problem N m) {v : RealSpace N}
variable {d : ℕ → ℝ} (h : ∀ n, 0 < d n) (hd0 : Tendsto d atTop (𝓝 0))
open Real

def potential : Scalar N := p.u • pinFunction p.pos p.hm p.x

theorem weight_value (t : ℝ) (U : Config N) :
    p.bare.weight t p.u U = exp (-t * p.potential U) := by
  change exp (-(p.u*t) * pinFunction p.pos p.hm p.x U) =
    exp (-t * (p.u * pinFunction p.pos p.hm p.x U))
  congr 1
  ring

theorem weight_initial : p.bare.weight 0 p.u = 1 := by
  ext U
  rw [p.weight_value,neg_zero,zero_mul,exp_zero]
  rfl

theorem weight_slope : HasDerivAt (fun t => p.bare.weight t p.u) (-p.potential) 0 := by
  let g : C(ℝ × Config N,ℝ) := ⟨fun z =>
      exp (-z.1 * p.potential z.2) * -p.potential z.2,
    ((continuous_fst.neg.mul (p.potential.continuous.comp continuous_snd)).rexp.mul
      (p.potential.continuous.comp continuous_snd).neg)⟩
  have e : g.curry 0 = -p.potential := by ext U; simp [g]
  rw [← e]
  apply curve_lift g.curry.continuous
  intro U t
  simp_rw [p.weight_value]
  simpa [g] using! ((hasDerivAt_id' t).neg.mul_const (p.potential U)).exp

include h hd0 in
theorem kick_slope (v : RealSpace N) :
    Tendsto (fun n => (d n)⁻¹ • (v - onReal (p.bare.weight (d n) p.u) v))
      atTop (𝓝 (onReal p.potential v)) := by
  have b : Tendsto d atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hd0,Eventually.of_forall fun n => (h n).ne'⟩
  have a := ((p.weight_slope.tendsto_slope_zero.comp b).neg)
  simp only [Function.comp_def,zero_add,p.weight_initial,← smul_neg,neg_sub,neg_neg] at a
  have r := ((real_continuous (N := N)).tendsto _).comp
    (a.prodMk_nhds (tendsto_const_nhds (x := v)))
  apply r.congr'
  exact Eventually.of_forall fun n => by
    dsimp only [Function.comp_def]
    rw [scale_real,real_sub,onReal_one]

end Problem
end KSVacuum.Physical
