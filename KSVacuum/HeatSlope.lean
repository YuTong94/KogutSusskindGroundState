import KSVacuum.RealExpansion

/-!
# Strong right derivative of heat on its generator domain
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical
open Haar Insertion Transfer Real Scalar

variable {N m : ℕ} (p : Problem N m)

namespace Problem

variable {t δ τ : ℝ} (ht : 0 < t) (hd : 0 < δ) {v w : RealSpace N}

variable {d : ℕ → ℝ} (h : ∀ n, 0 < d n) (hd0 : Tendsto d atTop (𝓝 0))

def heatSlope (r t : ℝ) := t⁻¹ * (1 - exp (-t*r))

theorem slope_range {r : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    heatSlope r t ∈ Set.Icc (0:ℝ) r := by
  unfold heatSlope
  have b := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hr)
  exact ⟨mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr b),
    (inv_mul_le_iff₀ ht).mpr (by linarith [add_one_le_exp (-t*r)])⟩

include h hd0 in
theorem slope_limit (r : ℝ) : Tendsto (fun n => heatSlope r (d n)) atTop (𝓝 r) := by
  have a : HasDerivAt (fun s : ℝ => 1 - exp (-s*r)) r 0 := by
    simpa using! ((((hasDerivAt_id' (0:ℝ)).neg.mul_const r).exp).const_sub 1)
  have b : Tendsto d atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hd0,Eventually.of_forall fun n => (h n).ne'⟩
  simpa only [Function.comp_def,zero_add,neg_zero,zero_mul,exp_zero,sub_self,sub_zero,
    smul_eq_mul,heatSlope] using a.tendsto_slope_zero.comp b

def heatDelta (ht : 0 < t) (v : RealSpace N) := t⁻¹ • (v - p.heatOp ht v)

theorem delta_coeff (i : ℕ) :
    ⟪p.basisReal i,p.heatDelta ht v⟫_ℝ = heatSlope (p.level i) t * ⟪p.basisReal i,v⟫_ℝ := by
  rw [heatDelta,real_inner_smul_right,inner_sub_right,p.heat_coeff,decay,heatSlope]
  ring

include h hd0 in
theorem heat_derivative (hv : p.ResolvesReal v) (hw : p.ResolvesReal w)
    (he : ∀ i, ⟪p.basisReal i,w⟫_ℝ = p.level i * ⟪p.basisReal i,v⟫_ℝ) :
    Tendsto (fun n => p.heatDelta (h n) v) atTop (𝓝 w) := by
  rw [← tendsto_sub_nhds_zero_iff]
  apply tendsto_zero_sq
  let f (n i : ℕ) :=
    ((heatSlope (p.level i) (d n) - p.level i)*⟪p.basisReal i,v⟫_ℝ)^2
  have e (n : ℕ) : (∑' i, f n i) = ‖p.heatDelta (h n) v - w‖^2 := by
    have a : p.ResolvesReal (p.heatDelta (h n) v) :=
      (hv.sub (p.resolves_heat (h n) v)).smul _
    rw [← (a.sub hw).parseval.tsum_eq]
    apply tsum_congr
    intro i
    rw [inner_sub_right,p.delta_coeff,he,← sub_mul]
  have lim (i : ℕ) : Tendsto (fun n => f n i) atTop (𝓝 0) := by
    simpa only [sub_self,zero_mul,zero_pow (by decide : 2 ≠ 0)] using
      (((slope_limit h hd0 (p.level i)).sub_const (p.level i)).mul_const
        ⟪p.basisReal i,v⟫_ℝ).pow 2
  have b (n i : ℕ) : ‖f n i‖ ≤ ⟪p.basisReal i,w⟫_ℝ^2 := by
    obtain ⟨a,c⟩ := slope_range (p.nonneg i) (h n)
    dsimp only [f]
    rw [Real.norm_of_nonneg (sq_nonneg _),he,mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have r := tendsto_tsum_of_dominated_convergence (f := f)
    hw.parseval.summable lim (Eventually.of_forall b)
  simp only [e,tsum_zero] at r
  exact r

end Problem
end KSVacuum.Physical
