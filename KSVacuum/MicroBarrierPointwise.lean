import KSVacuum.MicroBarrierLimit
import KSVacuum.MicroBarrierRatio

/-!
# Pointwise logarithmic comparison with the actual limiting magnetic kernel
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

variable {N M : ℕ} [NeZero N] [NeZero M] {a c R S C H : ℝ} {A B : Slice N M}
  {E : Profile (SpatialEdge N M)} {b : ℕ → Profile (SpatialEdge N M)}
  (d : InteriorData A c S C H spatialPotential E b) (t : TimeWindow c R S H)
  (z : AccurateStep a c R C H) (e : ∀ i, geodesic (A i) (B i) ≤ R/64)
include d t z e

/-- No estimate on the full product boundary or regularity of a killed
kernel enters this inequality. Both mesh comparisons are tested against
the same local initial datum before its singular limit is taken. -/
theorem InteriorData.pointwise :
    |log (kernelLimit a c spatialPotential A B / wkb a E b c B)| ≤
      errorPrice C * (Fintype.card (SpatialEdge N M):ℝ) * a^4 := by
  have q : logarithm A a R S E b c B = wkbLog a E b c B :=
    (extend_local t.radius t.inner t.chart (wkbLog a E b) c
      (inside_of_endpoint t.radius e)).eq_of_nhds
  apply scaled_ratio t z (SpatialEdge N M) d.price d.force (p := wkbLog a E b c B)
  · refine le_trans ?_ (d.lower_limit t z.toSmallStep e)
    rw [subProfile,lower,adjusted,q]
    have m := mask_inside z.pos t.time (t.inner.le.trans t.chart) z.boundary e
    apply le_trans (mul_le_mul_of_nonneg_left m (exp_pos _).le)
    refine le_of_eq (congrArg (fun u => exp u * mask A a c R univ B) ?_)
    unfold ramp
    ring
  refine (d.upper_limit t z.toSmallStep e).trans_eq ?_
  rw [superProfile,upper,adjusted,q,mul_neg_one,neg_neg]
  simp [ramp]

omit z

theorem InteriorData.asymptotic :
    ∀ᶠ a in 𝓝[>] (0:ℝ),
      |log (kernelLimit a c spatialPotential A B / wkb a E b c B)| ≤
        errorPrice C * (Fintype.card (SpatialEdge N M):ℝ) * a^4 :=
  (t.small_steps C).mono fun _ u => d.pointwise t u e

end Barrier

end KSVacuum.Physical.PW.Micro
