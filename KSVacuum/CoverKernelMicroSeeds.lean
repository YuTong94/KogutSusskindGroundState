import KSVacuum.CoverKernelMicroBridge
import KSVacuum.CoverKernelMicroDepth

/-!
# Microscopic seed for every admissible rectangle in both physical ranges
-/

noncomputable section
open Filter Topology Finset Real MeasureTheory
open scoped ContDiff Classical Quaternion ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice

open Physical Physical.PW.Micro

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms Perturbed.Variance.Roots
open Exhaustion hiding origin

variable {N M T N' M' T' j d L : ℕ} [NeZero N] [NeZero M] [NeZero T]
  [NeZero N'] [NeZero M'] [NeZero T']
  {r c R δ μ E ν D : ℝ} {K : ℕ → ℕ → ℝ}

namespace RootBounds
variable (h : RootBounds r c R δ μ E ν D K)
include h
open Barrier RectPlan

variable {B β S W ρ a C y : ℝ} (w : MicroEuler.Slab r S c)
  (t : TimeWindow c W S physicalDrift) (b : 0 < ρ) (u : 0 ≤ C)

def start (r c B β R δ μ E D : ℝ) (K : ℕ → ℕ → ℝ) (ρ C y a : ℝ) : Prop :=
  Seed B β (tensorRate μ) (tensorPrice 1 R δ μ E K) ρ c a
    (initialPrice B β R δ μ E D K C) (offsetPrice (constant r c)) y

include w t b u

theorem seed (m : Microscopic r c R δ (commonRate β μ ν) ρ W C a)
    (d : DepthOK (commonRate β μ ν) y a) :
    start r c B β R δ μ E D K ρ C y a := by
  refine ⟨m.window.positive,m.bound,h.initialPrice_nonneg B β u,entries r c,
    initialScalar (constant r c) a c,h.cover.admissible,?_⟩
  intro X Y T _ _ _ p sf f small x q v
  let V := baseLevel X Y T p sf f small
  exact ⟨h.invariant V,h.cover_initial w t b m p sf f small (d.fits x q v),
    initial_offset (constant r c) m.window.positive p m.window.small m.offset V.sites_nonneg⟩

variable (f : Elliptic.Rate B β) (coeff : UniformCoefficients r c S C) (q : 0 < y)
include f coeff q

theorem seeds :
    Weak.small (fun A => ∀ a, 0 < a → a ≤ A → start r c B β R δ μ E D K ρ C y a) ∧
    Weak.small (fun x => ∀ a, 0 < a → a ≤ x/Weak.R x^2 →
      start r c B β R δ μ E D K ρ C (y*x) a) := by
  have g := h.commonRate_pos f.pos
  have m := microscopic h.radius h.curvature g b w t u coeff
  constructor
  · obtain ⟨l,p,s,v⟩ := m.and (depth_fixed g q)
    refine ⟨l,p,s,?_⟩
    intro A _ a₀ a pa j
    obtain ⟨e,d⟩ := v a pa (j.trans a₀)
    exact h.seed w t b u e d
  obtain ⟨l,p,s,v⟩ := m
  have l₀ : Weak.small (fun x => x ≤ l) := ⟨l,p,s,fun _ _ e => e⟩
  apply (((depth_shrinking g q).and l₀).and (Weak.log_large 0)).mono
  rintro x px _ ⟨⟨d,lx⟩,e⟩ a pa j
  have i := j.trans ((spacing_le_size x ((le_max_left ..).trans e) px).trans lx)
  exact h.seed w t b u (v a pa i) (d a pa j)

end RootBounds

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
