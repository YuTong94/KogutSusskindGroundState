import KSVacuum.MicroBarrierData
import KSVacuum.MicroBarrierRamp

/-!
# Uniform drift and residual inequalities on the extended logarithm
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
variable {I : Type} [Fintype I] {a c R S C H s l : ℝ} {A Y : LinkField I}
  {V : LinkField I → ℝ} {E : Profile I} {b : ℕ → Profile I}

def logarithm (A : LinkField I) (a R S : ℝ) (E : Profile I) (b : ℕ → Profile I) :=
  extend A R S (wkbLog a E b)

variable (d : InteriorData A c S C H V E b) (t : TimeWindow c R S H)
  (z : SmallStep a c R C)
include d t z

theorem InteriorData.log_regular (hl : 0 < l) :
    Smooth l c Set.univ (logarithm A a R S E b) := by
  apply Smooth.extend t.radius t.inner t.chart
  intro s hs Y hy
  have m : s ∈ Set.Ioc 0 c := ⟨hl.trans_le hs.1,hs.2⟩
  exact log_smooth z.pos m.1 (d.action s m Y hy) (d.smooth s m Y hy)

theorem InteriorData.log_residual (hs : s ∈ Set.Ioc 0 c) (hy : Y ∈ balls A R) :
    |Barrier.residual a V (logarithm A a R S E b) s Y| ≤ residualTotal I a C * s^3 := by
  rw [logarithm,(extend_local t.radius t.inner t.chart _ s hy).residual_eq]
  exact d.residual t z hs (balls_mono t.inner.le hy)

theorem InteriorData.log_drift (hs : s ∈ Set.Ioc 0 c) (hy : Y ∈ balls A R) (e : I) :
    a * pairAt e (logarithm A a R S E b s) (height A e) Y ≤
      driftLimit H*c - height A e Y/c := by
  have g := d.grad_uniform t z hs (balls_mono t.inner.le hy) e
  have h : height A e Y ≤ pairAt e (sigma A) (height A e) Y :=
    sigma_pair A e Y ((balls_iff.mp hy e).le.trans (t.inner.le.trans t.chart))
  have q := (div_le_div_of_nonneg_right h t.time.le).trans
    (div_le_div_of_nonneg_left ((height_nonneg A e Y).trans h) hs.1 hs.2)
  refine le_trans ?_ (sub_le_sub_left q (driftLimit H*c))
  rw [le_sub_iff_add_le,pairAt,pairAt,mul_sum,sum_div,← sum_add_distrib]
  apply (le_abs_self _).trans
  refine (sum_three (B := (H+1)*c) ?_).trans_eq (by unfold driftLimit; ring)
  intro i
  rw [logarithm,(extend_local t.radius t.inner t.chart _ s hy).grad_at]
  have p := (abs_mul (a*grad e i (wkbLog a E b) s Y + diff e i (sigma A) Y/s)
    (diff e i (height A e) Y)).le
  refine le_trans (le_of_eq ?_) (p.trans ((mul_le_of_le_one_right (abs_nonneg _)
    (height_diff_le A e Y i)).trans (g i)))
  unfold grad
  congr 1
  ring

theorem InteriorData.log_factor (hs : s ∈ Set.Ioc 0 c) (hy : Y ∈ balls A R) (e : I) :
    -loss a c R H * factor A a c R e Y ≤
      drift e a (logarithm A a R S E b s) (factor A a c R e) Y :=
  factor_bound z.pos t.time z.time (t.inner.le.trans t.chart) (driftLimit_nonneg d.force)
    t.scale z.boundary e (balls_iff.mp hy e) (d.log_drift t z hs hy e)

end Barrier

end KSVacuum.Physical.PW.Micro
