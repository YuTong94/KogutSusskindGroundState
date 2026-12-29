import KSVacuum.CoverKernelMicroPrediction
import KSVacuum.CoverKernelMicroAllowance
import KSVacuum.VarianceSymmetryTransfer

/-!
# Fourth-order microscopic root error after fitting all five orders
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

variable {η₀ ρ a : ℝ} (V : Edge N M T → GroupQ) (x : Vert N M T)
  (s : SourceWindow R δ η₀ ρ a) (fit : FitsWindow N M T (treeDepth η₀ a))
  (v : Curvature V (threshold ρ a))
variable (p₀ : 0 < η₀) (m : η₀ ≤ μ) (b : 0 < ρ)
include s fit v p₀ m b

theorem predicted :
    |expansionAt r c a V x - prediction r c (treeDepth η₀ a) V x a| ≤
      5 * (E + finitePrice 4 (fun i => K i (11-2*i))) * a^4 := by
  have e := order_loss (F := fun j => rootOrder r c V j x)
    (U := polynomial r c (treeDepth η₀ a) V x) s.positive.le 0
    (fun j hj => h.allowance V x s fit v m hj)
  rw [sub_zero,sub_zero,div_eq_inv_mul] at e
  exact e.trans (orderLoss_four s.positive (fun _ hj =>
    taylorAllowance_four s.positive s.small p₀ b (mul_nonneg zero_le_two logCost_pos.le)
      h.size (finitePrice_nonneg ..) s.scale hj))

def sourcePrice (B β E : ℝ) (K : ℕ → ℕ → ℝ) :=
  5 * (E + finitePrice 4 (fun i => K i (11-2*i))) + |quadraticCost (matrixPrice B β)|

omit s fit v p₀ m b in
theorem sourcePrice_nonneg (B β : ℝ) : 0 ≤ sourcePrice B β E K :=
  add_nonneg (mul_nonneg (by norm_num) (add_nonneg h.size (finitePrice_nonneg ..))) (abs_nonneg _)

theorem root_error {B β : ℝ} (e : MicroEuler.Short r) (p : 0 < c) (u : c < r)
    (sf : scale c ≤ B) (w : Elliptic.Rate B β) (small : 2*β ≤ jointExponent B)
    (Y : Responses identityAxis identityAxis c) (l : η₀ ≤ rateOf β) :
    RootError r a Y (jets N M T r c (treeDepth η₀ a)) (anchor N M T r c)
      (sourcePrice B β E K) V := by
  intro y
  rw [sourcePrice,add_mul]
  refine (abs_sub_le _ _ _).trans
    (add_le_add (h.predicted V y s fit v p₀ m b) ((h.prediction_bound V y e p u sf w small Y
      s.positive fit).trans ?_))
  rw [div_le_iff₀ s.positive,mul_assoc _ (a^4),← pow_succ]
  exact mul_le_mul_of_nonneg_left
    (logWindow_five a s.positive p₀ (show logBox η₀ a ≤ treeDepth η₀ a from Nat.le_add_right ..) l)
    (abs_nonneg _)

end RootBounds

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
