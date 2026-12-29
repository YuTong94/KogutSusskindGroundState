import KSVacuum.MicroLocalRootBounds
import KSVacuum.MicroLocalKernel

/-!
# The microscopic slice and its five analytic roots on one common range
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open scoped Quaternion RealInnerProductSpace
open Physical Physical.PW.Micro Physical.MicroEuler
open Perturbed.Variance.Roots Atlas
variable {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T]
  {r S δ c : ℝ} {U V : Edge N M T → GroupQ}
open Locality Finset
variable {i : ℕ} {k p C : ℝ}
open Barrier

/-- The free microscopic duration is chosen before the spatial ratio and all the periods. -/
structure Initialized (c : ℝ) where
  r : ℝ
  S : ℝ
  C : ℝ
  R : ℝ
  μ : ℝ
  E : ℝ
  ν : ℝ
  D : ℝ
  K : ℕ → ℕ → ℝ
  slab : Slab r S c
  time : TimeWindow c (S/2) S physicalDrift
  pos : 0 ≤ C
  coeff : UniformCoefficients r c S C
  roots : RootBounds r c R S μ E ν D K

theorem initialized :
    ∀ᶠ c in 𝓝[>] (0:ℝ), Nonempty (Initialized c) := by
  obtain ⟨l,hl,kl⟩ := half_level.larger
  have joint : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ S in 𝓝[>] (0:ℝ), ∀ᶠ c in 𝓝[>] (0:ℝ),
      ∃ b : Initialized c, b.r = r ∧ b.S = S := by
    filter_upwards [all_orders 3 hl half_level,small_ratio half_level.pos,
      uniform_coefficients,physical_windows,small_eventually] with r t d u z g
    obtain ⟨C,p,f⟩ := u
    filter_upwards [z] with S b
    filter_upwards [b,Ioo_mem_nhdsGT (half_pos g.pos)] with c i j
    obtain ⟨R,μ,E,ν,D,K,h⟩ := physical_roots i.1 j.2.le half_level d kl t
    exact ⟨⟨r,S,C,R,μ,E,ν,D,K,i.1,i.2,p,f i.1 j.2.le,h⟩,rfl,rfl⟩
  obtain ⟨r,u⟩ := joint.exists
  obtain ⟨S,v⟩ := u.exists
  exact v.mono fun _ h => ⟨h.choose⟩

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
