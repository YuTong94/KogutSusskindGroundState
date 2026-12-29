import KSVacuum.MicroBarrierInitial
import KSVacuum.MicroHeatTimeLimit
import KSVacuum.MicroHeatLimitBounds

/-!
# The small-time endpoint limit of the full convolution on either chart
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

variable {N M : ℕ} [NeZero N] [NeZero M] {a R c : ℝ}
  {A : Slice N M} {P : Profile (SpatialEdge N M)}

theorem Initial.convolution (h : Initial a R A P) (ha : 0 < a) (hc : 0 < c)
    (small : 36*(a*c) ≤ 1) (hr : 0 < R) (B : Slice N M) :
    Tendsto (fun t : ℝ => act (balls A R) (kernelLimit a (c-t) spatialPotential) (P t) B)
      (𝓝[>] 0) (𝓝 (kernelLimit a c spatialPotential A B)) := by
  let T := Set.projIcc (c/2) c (half_le_self hc.le)
  let g := fun t : ℝ => kernelLimit a (T (c-t)) spatialPotential B
  have k := spatial_interval ha (half_pos hc) small B
  obtain ⟨L,b⟩ := isCompact_univ.exists_bound_of_continuousOn k.continuousOn
  have d : Continuous (fun z : ℝ × Slice N M => (T (c-z.1),z.2)) :=
    (continuous_projIcc.comp (continuous_const.sub continuous_fst)).prodMk continuous_snd
  have e : Continuous (Function.uncurry g) := k.comp d
  have m : ∀ t Y, |g t Y| ≤ L := by
    intro t Y
    rw [← Real.norm_eq_abs]
    exact b (T (c-t),Y) (Set.mem_univ _)
  have w (t : ℝ) (ht : 0 ≤ t) (u : t ≤ c/2) :
      g t = kernelLimit a (c-t) spatialPotential B := by
    unfold g T
    rw [Set.projIcc_of_mem _ (show c-t ∈ Set.Icc (c/2) c from
      ⟨by linarith,by linarith⟩)]
  have q := h.against ha hr e m
  rw [w 0 le_rfl (half_pos hc).le,sub_zero,limit_symm _ _ _ B A] at q
  refine q.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hc)] with t ht
  rw [w t ht.1.le ht.2.le]
  rfl

end Barrier

end KSVacuum.Physical.PW.Micro
