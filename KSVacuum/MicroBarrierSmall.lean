import KSVacuum.MicroBarrierData

/-!
# Small-parameter estimates for the boundary layer and the bridge exit probability
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

theorem exponential_small {β : ℝ} (h : 0 < β) (B : ℝ) (n : ℕ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), B * exp (-β/a) ≤ a^n := by
  have q : Tendsto (fun a : ℝ => β/a) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop h
  have d := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp q).const_mul (B/β^n)
  filter_upwards [d.eventually (gt_mem_nhds (show B/β^n * 0 < 1 by simp)),
    self_mem_nhdsWithin] with a m p
  have ha : 0 < a := p
  have e : B/β^n * ((β/a)^n * exp (-(β/a))) = B * exp (-β/a) / a^n := by
    rw [neg_div,div_pow]
    field_simp
  change B/β^n * ((β/a)^n * exp (-(β/a))) < 1 at m
  rw [e,div_lt_one (by positivity)] at m
  exact m.le

structure AccurateStep (a c R C H : ℝ) : Prop extends SmallStep a c R C where
  leak : leakage a c (radial R) ≤ a^4
  correction : loss a c R H ≤ a^4
  bridge : exitCost a c R ≤ a^4

variable {c R S H : ℝ} (t : TimeWindow c R S H)
include t

theorem TimeWindow.leakage_small :
    ∀ᶠ a in 𝓝[>] (0:ℝ), leakage a c (radial R) ≤ a^4 := by
  have u := radial_pos t.radius (t.inner.le.trans t.chart)
  have v := t.time
  simpa only [one_mul,leakage] using
    exponential_small (by positivity : 0 < radial R/(8*c)) 1 4

theorem TimeWindow.loss_small :
    ∀ᶠ a in 𝓝[>] (0:ℝ), loss a c R H ≤ a^4 := by
  have u := radial_pos t.radius (t.inner.le.trans t.chart)
  have v := t.time
  filter_upwards [exponential_small (by positivity : 0 < radial R/(8*c))
    ((1+driftLimit H)/2) 5,self_mem_nhdsWithin] with a w ha
  have p : 0 < a := ha
  rw [loss,penalty,leakage,show (1+driftLimit H)/(2*a) = (1+driftLimit H)/2/a by ring,
    div_mul_eq_mul_div,div_le_iff₀ p,← pow_succ]
  exact w

theorem TimeWindow.exit_small :
    ∀ᶠ a in 𝓝[>] (0:ℝ), exitCost a c R ≤ a^4 := by
  have h := t.radius
  have p := t.time
  filter_upwards [exponential_small (by positivity : 0 < R^2/(256*c)) bridgePrice 4] with a w
  rw [exitCost,show -(1/256)*R^2/(a*c) = -(R^2/(256*c))/a by ring]
  exact w

theorem TimeWindow.small_steps (C : ℝ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), AccurateStep a c R C H := by
  have p : ∀ᶠ a in 𝓝 (0:ℝ), a*(4*C) < c :=
    (show Continuous (fun a : ℝ => a*(4*C)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using t.time))
  have v : ∀ᶠ a in 𝓝 (0:ℝ), 36*(a*c) < 1 :=
    (show Continuous (fun a : ℝ => 36*(a*c)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simp))
  filter_upwards [t.leakage_small,t.exit_small,t.loss_small,
    p.filter_mono nhdsWithin_le_nhds,v.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsGT t.time,
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with a m u w k y z g
  have q : a^4 ≤ 1/2 := by
    have b := pow_le_pow_left₀ g.1.le g.2.le 4
    exact b.trans (by norm_num)
  exact ⟨⟨z.1,z.2.le,y.le,k.le,m.trans q,u.trans q⟩,m,w,u⟩

end Barrier

end KSVacuum.Physical.PW.Micro
