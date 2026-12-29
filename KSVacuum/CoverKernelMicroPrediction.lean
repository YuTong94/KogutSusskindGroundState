import KSVacuum.CoverKernelMicroTaylor
import KSVacuum.CoverKernelMicroQuadratic

/-!
# Microscopic Taylor sum with its assigned quadratic term and exact scalar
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

def prediction (r c : ℝ) (L : ℕ) (V : Edge N M T → GroupQ) (x : Vert N M T) (a : ℝ) :=
  polynomial r c L V x 0 / a + ∑ i ∈ range 4, a^i * polynomial r c L V x (i+1)

namespace RootBounds
variable (h : RootBounds r c R δ μ E ν D K)
include h

variable {B β : ℝ} (s : MicroEuler.Short r) (p : 0 < c) (u : c < r)
  (sf : scale c ≤ B) (w : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
  (Y : Responses identityAxis identityAxis c)
include s p u sf w small Y

theorem leading :
    polynomial r c L V x 0 =
      evaluate (jets N M T r c L 0 2) (root x) V + rootHigher (jets N M T r c L) (root x) V := by
  rw [h.separate V x (by decide : 0 ≤ 4),flat_energy s p u sf w small Y x,zero_add,
    show Icc 2 (10-2*0) = insert 2 (Icc 3 10) from by decide,sum_insert (by decide),rootHigher]

theorem prediction_identity (a : ℝ) :
    prediction r c L V x a -
      (correctionScalar (anchor N M T r c) a + rootSeries Y (jets N M T r c L) a (root x) V) =
      (evaluate (jets N M T r c L 0 2) (root x) V - rootQuadratic Y (root x) V) / a := by
  rw [prediction,h.leading V x s p u sf w small Y,h.positive_orders V x a,rootSeries]
  ring

theorem prediction_bound {a : ℝ} (pa : 0 < a) (fit : FitsWindow N M T L) :
    |prediction r c L V x a -
      (correctionScalar (anchor N M T r c) a + rootSeries Y (jets N M T r c L) a (root x) V)| ≤
      |quadraticCost (matrixPrice B β)| * exp (-rateOf β * L) / a := by
  rw [h.prediction_identity V x s p u sf w small Y a,abs_div,abs_of_pos pa]
  apply div_le_div_of_nonneg_right _ pa.le
  exact (h.quadratic s p u sf w small Y x fit V).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le)

end RootBounds

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
