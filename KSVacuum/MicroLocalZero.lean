import KSVacuum.MicroLocalDecomposition
import KSVacuum.MicroLocalInitial

/-!
# The zeroth transport coefficient has a uniform local decomposition
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler.Locality

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open Finset Haar
variable {x y : Input N M} {r k l q C : ℝ}
variable {f g : Source N M} {a : SpatialSite N M} {D p : ℝ}

theorem zero_decomposition (h : Level k) (v : Level p) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ C, Decomposition r k p C 0 := by
  obtain ⟨l,hl,kl⟩ := h.larger
  filter_upwards [tame_zero h v,small_eventually,
    small_ratio (show 0 < (l-k)/4 by linarith)] with r d s w
  obtain ⟨A,b⟩ := d
  refine ⟨A,(b 1 1 (0,.x)).nonneg,fun e => b _ _ e,?_⟩
  intro N M _ _ x u
  have z (e : SpatialEdge N M) (t : I) :
      ContDiffAt ℂ ∞ (edgeFirst r e) (track r x t) := by
    have j := (u.track_mem h s kl w t).admissible hl s
    exact (contDiffAt_const.sub (ContDiffAt.sum (fun i _ => angularC_smooth
      (momentumC_smooth s j e i) e i))).div_const _
  simp only [coeff_zero,← edgeFirst_sum,edgeCoeff]
  exact initialCoeff_sum z

end KSVacuum.Physical.MicroEuler.Locality
