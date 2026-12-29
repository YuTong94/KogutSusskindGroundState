import KSVacuum.CoverKernelMicroError
import KSVacuum.CoverKernelMicroTransfer
import KSVacuum.CoverKernelMicroSmall
import KSVacuum.CoverKernelRectSeed

/-!
# Initial density estimate with a single microscopic scalar and cover list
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

def commonRate (β μ ν : ℝ) :=
  min (min μ (rateOf β)) (entryRate (tensorRate μ) (replicationRate μ ν))

theorem commonRate_pos {β : ℝ} (q : 0 < β) : 0 < commonRate β μ ν :=
  lt_min (lt_min h.rate (half_pos (half_pos (half_pos q))))
    (entryRate_pos (tensorRate_pos h.rate) (replicationRate_pos h.rate h.crossRate))

def initialPrice (B β R δ μ E D : ℝ) (K : ℕ → ℕ → ℝ) (C : ℝ) :=
  2*errorPrice C + sourcePrice B β E K + coverPrice R δ μ E D K

theorem initialPrice_nonneg (B β : ℝ) {C : ℝ} (u : 0 ≤ C) :
    0 ≤ initialPrice B β R δ μ E D K C :=
  add_nonneg (add_nonneg (mul_nonneg zero_le_two (errorPrice_pos u).le)
    (h.sourcePrice_nonneg B β)) h.coverPrice_nonneg

variable {B β S W ρ a C : ℝ} (w : MicroEuler.Slab r S c)
  (t : TimeWindow c W S physicalDrift) (b : 0 < ρ)
  (m : Microscopic r c R δ (commonRate β μ ν) ρ W C a)
  (p : 0 < c) (sf : scale c ≤ B) (f : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
  (fit : FitsWindow N M T (treeDepth (commonRate β μ ν) a))
include w t b m p sf f small fit

theorem finite_initial :
    let V := baseLevel N M T p sf f small
    V.InitialEstimate ρ a (jets N M T r c (treeDepth (commonRate β μ ν) a))
      (initialScalar (anchor N M T r c) a c * V.sites) (2*errorPrice C + sourcePrice B β E K)
      (density (kernelLimit a c spatialPotential)) := by
  let V := baseLevel N M T p sf f small
  have e := m.inside.trans_lt
    ((div_le_self t.radius.le (by norm_num : (1:ℝ) ≤ 64)).trans_lt t.inner)
  refine m.relative.initial (V := V) w m.inside e ?_
  intro U hu
  have v : Curvature U (threshold ρ a) := (show Round U (threshold ρ a) from hu).chordal
  exact h.root_error U m.window fit v (h.commonRate_pos f.pos)
    ((min_le_left ..).trans (min_le_left ..)) b w.short p w.small sf f small V.D
    ((min_le_left ..).trans (min_le_right ..))

theorem cover_initial :
    let V := baseLevel N M T p sf f small
    V.InitialEstimate ρ a (entries r c) (initialScalar (constant r c) a c * V.sites)
      (initialPrice B β R δ μ E D K C) (density (kernelLimit a c spatialPotential)) := by
  intro V U hu
  obtain ⟨q,d,u⟩ := h.finite_initial w t b m p sf f small fit U hu
  have e := h.transfer m.window.positive m.window.small V (h.commonRate_pos f.pos)
    (min_le_right ..) (show logBox (commonRate β μ ν) a ≤ treeDepth (commonRate β μ ν) a
      from Nat.le_add_right ..) fit U
  refine ⟨q,d,((abs_sub_le _ _ _).trans (add_le_add u e)).trans_eq ?_⟩
  rw [initialPrice,add_mul _ (coverPrice ..),add_mul _ (coverPrice .. * _)]

end RootBounds

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
