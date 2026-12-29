import KSVacuum.MicroBarrierAdmissible
import KSVacuum.MicroBarrierSigns

/-!
# Construction of both comparison functions with the extended unit-mass datum
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
variable {I : Type} [Fintype I] {a c R S C H s l : ℝ} {A Y : LinkField I}
  {V : LinkField I → ℝ} {E : Profile I} {b : ℕ → Profile I}

def density (A : LinkField I) (a R S : ℝ) (E : Profile I) (b : ℕ → Profile I) : Profile I :=
  fun s Y => exp (logarithm A a R S E b s Y)

def subProfile (A : LinkField I) (a l c R S C H : ℝ)
    (E : Profile I) (b : ℕ → Profile I) :=
  lower A a c R (adjusted (logarithm A a R S E b) (-residualTotal I a C)
    (-(Fintype.card I:ℝ) * loss a c R H) l)

def superProfile (A : LinkField I) (a l R S C : ℝ) (E : Profile I) (b : ℕ → Profile I) :=
  upper (adjusted (logarithm A a R S E b) (residualTotal I a C) 0 l)

theorem Datum.shrink (d : Datum A S E b) (h : R ≤ S) : Datum A R E b := by
  obtain ⟨K,m⟩ := d.classical
  obtain ⟨B,g⟩ := d.bounded
  exact ⟨⟨K,m.mono fun _ v Y hy => v Y (balls_mono h hy)⟩,
    ⟨B,g.mono fun _ v Y hy => v Y (balls_mono h hy)⟩,d.vanishing⟩

variable (d : InteriorData A c S C H V E b) (t : TimeWindow c R S H)
  (z : SmallStep a c R C)
include d t z

theorem InteriorData.test_upper (hl : 0 < l) :
    Subsolution (balls A R) a l c V (superProfile A a l R S C E b) := by
  have f := d.log_regular t z hl
  apply upper_test (f.adjusted_of_smooth (residualTotal I a C) 0)
  intro s hs Y hy
  have m := abs_le.mp (d.log_residual t z ⟨hl.trans_le hs.1,hs.2⟩ hy)
  rw [residual_adjusted _ _ (f s hs Y trivial).toRegularAt]
  linarith only [m.1,m.2]

theorem InteriorData.test_lower (hl : 0 < l) :
    Subsolution (balls A R) a l c V (subProfile A a l c R S C H E b) := by
  have f := d.log_regular t z hl
  refine lower_test (δ := loss a c R H)
    (f.adjusted_of_smooth (-residualTotal I a C) (-(Fintype.card I:ℝ) * loss a c R H))
    z.pos t.time t.radius (t.inner.le.trans t.chart) ?_ ?_
  · intro s hs Y hy
    have m := abs_le.mp (d.log_residual t z ⟨hl.trans_le hs.1,hs.2⟩ hy)
    rw [residual_adjusted _ _ (f s hs Y trivial).toRegularAt]
    linarith only [m.1,m.2]
  intro s hs Y hy e
  rw [drift_adjusted]
  exact d.log_factor t z ⟨hl.trans_le hs.1,hs.2⟩ hy e

theorem InteriorData.initial_density : Initial a R A (density A a R S E b) := by
  apply (d.initial.shrink t.inner.le).initial z.pos t.radius (t.inner.le.trans t.chart)
  · filter_upwards [Ioo_mem_nhdsGT t.time] with s hs
    exact (d.log_regular t z hs.1).density.joint.at_time (s := s) ⟨le_rfl,hs.2.le⟩
  exact Eventually.of_forall fun s Y hy => congrArg exp
    (extend_local t.radius t.inner t.chart (wkbLog a E b) s hy).eq_of_nhds

end Barrier

end KSVacuum.Physical.PW.Micro
