import KSVacuum.CoverKernelMicroCompare
import KSVacuum.CoverKernelMicroInitial
import KSVacuum.VarianceSymmetryExtract

/-!
# Gauge symmetry removes all linear terms in the finite microscopic list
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

variable (V : Edge N M T → GroupQ) (x : Vert N M T)

def polynomial (r c : ℝ) (L : ℕ) (V : Edge N M T → GroupQ)
    (x : Vert N M T) (j : ℕ) :=
  ∑ d ∈ range (10-2*j+1), evaluate (jets N M T r c L j d) (root x) V

theorem polynomial_line :
    polynomial r c L V x j = directionalSum (chart N M T r c j (root x)) (10-2*j)
      (boxAngles N M T (root x) L V) :=
  boxTaylor_eq (root x) L V (chart N M T r c j) _

theorem zero_evaluation :
    evaluate (jets N M T r c L j 0) (root x) V = chart N M T r c j (root x) 0 := by
  rw [jets,treeJet_evaluate,iteratedFDeriv_zero_apply]
  simp

namespace RootBounds
variable (h : RootBounds r c R δ μ E ν D K)
include h

theorem linear_zero (hj : j ≤ 4) :
    evaluate (jets N M T r c L j 1) (root x) V = 0 := by
  rw [jets,jetTensor_linear _ _ (h.germ hj)]
  simp [evaluate, Series.contribution]

theorem separate (hj : j ≤ 4) :
    polynomial r c L V x j = chart N M T r c j (root x) 0 +
      ∑ d ∈ Icc 2 (10-2*j), evaluate (jets N M T r c L j d) (root x) V := by
  have b : range (10-2*j+1) = range 2 ∪ Icc 2 (10-2*j) := by
    ext d
    rw [mem_range,mem_union,mem_range,mem_Icc]
    omega
  have w : Disjoint (range 2) (Icc 2 (10-2*j)) :=
    disjoint_left.mpr fun _ a g => (mem_range.mp a).not_ge (mem_Icc.mp g).1
  rw [polynomial,b,sum_union w,sum_range_succ,sum_range_one,
    zero_evaluation,h.linear_zero V x hj,add_zero]

theorem positive_orders (a : ℝ) :
    (∑ j ∈ range 4, a^j * polynomial r c L V x (j+1)) =
      correctionScalar (anchor N M T r c) a + rootCorrections (jets N M T r c L) a (root x) V := by
  rw [correctionScalar,reindex_corrections,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have e := mem_range.mp hi
  rw [h.separate V x (show i+1 ≤ 4 from e),chart,root_projects,shifted_zero,h.constant_site e,mul_add]

end RootBounds

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
