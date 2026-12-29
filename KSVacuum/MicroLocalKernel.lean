import KSVacuum.MicroLocalDerivatives
import KSVacuum.CoverKernelMicroRelative

/-!
# A common microscopic logarithmic error bound independent of the spatial periods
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
open Haar.Forest.Rect.Mesh.MicroSlice

theorem uniform_kernel :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ H, 0 < H ∧
      ∀ᶠ S in 𝓝[>] (0:ℝ), ∀ᶠ c in 𝓝[>] (0:ℝ),
        Slab r S c ∧ c ≤ r/2 ∧ ∀ᶠ a in 𝓝[>] (0:ℝ), Relative r c a (S/2) H := by
  filter_upwards [uniform_coefficients,Barrier.physical_windows,small_eventually] with r b d u
  obtain ⟨C,v,g⟩ := b
  refine ⟨Barrier.errorPrice C,Barrier.errorPrice_pos v,?_⟩
  filter_upwards [d] with S h
  filter_upwards [h,Ioo_mem_nhdsGT (half_pos u.pos)] with c j k
  exact ⟨j.1,k.2.le,relative_eventually j.1 j.2 v (g j.1 k.2.le)⟩

theorem uniform_tori :
    ∃ r S c H : ℝ, Slab r S c ∧ 0 < H ∧
      ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ (N M : ℕ) [NeZero N] [NeZero M] (X Y : State N M),
        (∀ i, geodesic (X i) (Y i) ≤ S/128) →
        0 < kernelLimit a c spatialPotential X Y ∧ 0 < Barrier.parametrix r c a X Y ∧
        |Real.log (kernelLimit a c spatialPotential X Y / Barrier.parametrix r c a X Y)| ≤
          H * (Fintype.card (SpatialEdge N M):ℝ) * a^4 := by
  obtain ⟨r,H,h,b⟩ := uniform_kernel.exists
  obtain ⟨S,d⟩ := b.exists
  obtain ⟨c,t,_,u⟩ := d.exists
  refine ⟨r,S,c,H,t,h,?_⟩
  filter_upwards [u] with a z
  intro N M _ _ X Y e
  apply z N M X Y
  intro i
  linarith only [e i]

end KSVacuum.Physical.MicroEuler.Locality
