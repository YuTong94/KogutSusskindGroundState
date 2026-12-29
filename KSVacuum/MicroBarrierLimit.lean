import KSVacuum.MicroBarrierTests
import KSVacuum.MicroBarrierComparison
import KSVacuum.MicroBarrierMass

/-!
# Removing the initial time cutoff from both stopped inequalities
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

variable {N M : ℕ} [NeZero N] [NeZero M] {a c R S C H l : ℝ} {A B : Slice N M}
  {E : Profile (SpatialEdge N M)} {b : ℕ → Profile (SpatialEdge N M)}
  (d : InteriorData A c S C H spatialPotential E b) (t : TimeWindow c R S H)
  (z : SmallStep a c R C) (e : ∀ i, geodesic (A i) (B i) ≤ R/64)

omit [NeZero N] [NeZero M] in
theorem inside_of_endpoint (hr : 0 < R) (u : ∀ i, geodesic (A i) (B i) ≤ R/64) :
    B ∈ balls A R :=
  balls_iff.mpr fun i => (u i).trans_lt (by linarith only [hr])

include d t z

theorem InteriorData.density_continuous (hl : l ∈ Set.Ioc 0 c) :
    Continuous (density A a R S E b l) :=
  (d.log_regular t z hl.1).density.joint.at_time (s := l) ⟨le_rfl,hl.2⟩

include e

theorem InteriorData.lower_limit :
    subProfile A a 0 c R S C H E b c B ≤ kernelLimit a c spatialPotential A B := by
  have h := (d.initial_density t z).convolution z.pos t.time z.bound t.radius B
  have w : Tendsto (fun l => subProfile A a l c R S C H E b c B) (𝓝[>] 0)
      (𝓝 (subProfile A a 0 c R S C H E b c B)) := by
    apply Continuous.continuousWithinAt
    simp only [subProfile,lower,adjusted,ramp]
    fun_prop
  apply le_of_tendsto_of_tendsto w h
  filter_upwards [Ioo_mem_nhdsGT t.time] with l hl
  refine (d.test_lower t z hl.1).kernel_upper z.pos hl.1 hl.2 z.bound
    (inside_of_endpoint t.radius e) (d.density_continuous t z ⟨hl.1,hl.2.le⟩)
    (fun _ => (exp_pos _).le) ?_
  intro Y _
  rw [subProfile,lower,adjusted_base]
  exact mul_le_of_le_one_right (exp_pos _).le (mask_le_one ..)

theorem InteriorData.upper_limit :
    (1-exitCost a c R)^Fintype.card (SpatialEdge N M) *
      kernelLimit a c spatialPotential A B ≤ -superProfile A a 0 R S C E b c B := by
  have p : R/64 ≤ R := by linarith only [t.radius]
  have q : 0 < R/64 := by linarith only [t.radius]
  have h := ((d.initial_density t z).shrink p).convolution z.pos t.time z.bound q B
  have w : Tendsto (fun l => -superProfile A a l R S C E b c B) (𝓝[>] 0)
      (𝓝 (-superProfile A a 0 R S C E b c B)) := by
    apply Continuous.continuousWithinAt
    simp only [superProfile,upper,adjusted,ramp]
    fun_prop
  apply le_of_tendsto_of_tendsto (h.const_mul _) w
  filter_upwards [Ioo_mem_nhdsGT t.time] with l hl
  refine (d.test_upper t z hl.1).kernel_lower z.pos hl.1 hl.2 z.bound
    (inside_of_endpoint t.radius e) (d.density_continuous t z ⟨hl.1,hl.2.le⟩)
    (fun _ => (exp_pos _).le) ?_ t.short (z.cost.trans (by norm_num)) e
  intro Y _
  rw [superProfile,upper,adjusted_base,density,mul_neg_one]

end Barrier

end KSVacuum.Physical.PW.Micro
