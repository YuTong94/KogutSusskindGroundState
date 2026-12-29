import KSVacuum.CoverKernelMicroOrder
import KSVacuum.VarianceSymmetryExterior
import KSVacuum.VarianceSymmetryTiling

/-!
# Microscopic analytic, symmetry and comparison hypotheses before Taylor extraction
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

/-- The five rooted functions on physical independent angles. -/
def chart (N M T : ℕ) [NeZero N] [NeZero M] [NeZero T] (r c : ℝ) (j : ℕ)
    (v : Energy.Lattice) (X : Edge N M T → Color) :=
  rootOrder r c (shiftedParent 1 X) j (project N M T v)

/-- These are bounds on the physical sources themselves. In particular
the comparison between periods only concerns values, before taking any
endpoint derivatives or choosing a finite list of lifted Taylor slots. -/
structure RootBounds (r c R δ μ E ν D : ℝ) (K : ℕ → ℕ → ℝ) : Prop where
  radius : 0 < R
  curvature : 0 < δ
  rate : 0 < μ
  size : 0 ≤ E
  crossRate : 0 < ν
  crossPrice : 0 ≤ D
  cost : ∀ {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T], ∀ j ≤ 4,
    ∀ (x : Vert N M T) (X : Edge N M T → Color), ‖X‖ < R →
      Costed (K j) X (fun Y => rootOrder r c (shiftedParent 1 Y) j x)
  exterior : ∀ {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T], ∀ j ≤ 4,
    ExteriorAt (fun U : Edge N M T → GroupQ => rootOrder r c U j) δ μ E
  gauge : ∀ {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T], ∀ j ≤ 4,
    ∀ (U : Edge N M T → GroupQ) H x, Curvature U δ →
      rootOrder r c U j x = rootOrder r c (changeFrame U H) j x
  shift : ∀ {N M T : ℕ} [NeZero N] [NeZero M] [NeZero T], ∀ j ≤ 4,
    ∀ (U : Edge N M T → GroupQ) (x z : Vert N M T), Curvature U δ →
      rootOrder r c (fun e => U (e.1+z,e.2)) j x = rootOrder r c U j (x+z)
  compare : ∀ {N M T N' M' T' : ℕ} [NeZero N] [NeZero M] [NeZero T]
      [NeZero N'] [NeZero M'] [NeZero T'], ∀ j ≤ 4, ∀ (h : ParentTiling N M T N' M' T')
      (L : ℕ), FitsWindow N M T L → ∀ U, Curvature U δ → ∀ v,
      |rootOrder r c U j (project N M T v) -
       rootOrder r c (U ∘ h.edge) j (project N' M' T' v)| ≤ D * exp (-ν*L)

namespace RootBounds
variable (h : RootBounds r c R δ μ E ν D K)
include h

theorem influence (hj : j ≤ 4) (v : Energy.Lattice) :
    Influence (project N M T v) (jetRadius R δ) μ E (K j) (chart N M T r c j v) :=
  costed_influence _ (fun V => rootOrder r c V j (project N M T v))
    h.radius h.curvature h.rate h.size (h.cost j hj _) (h.exterior j hj _)

end RootBounds

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
