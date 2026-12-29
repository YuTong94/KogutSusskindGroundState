import KSVacuum.CoverKernelMicroWindow

/-!
# Coefficientwise microscopic Taylor remainder on the aligned field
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
include s fit v

omit h s in
theorem source_angle :
    ‖boxAngles N M T (root x) (treeDepth η₀ a) V‖ ≤
      windowAngle 1 η₀ ρ (2*Rect.logCost) 1 a :=
  treeDepth_angle V (root x) (by simpa using v) fit

theorem remainder (hj : j ≤ 4) :
    |chart N M T r c j (root x) (boxAngles N M T (root x) (treeDepth η₀ a) V) -
      polynomial r c (treeDepth η₀ a) V x j| ≤
      finitePrice 4 (fun i => K i (11-2*i)) *
        (windowAngle 1 η₀ ρ (2*Rect.logCost) 1 a)^(11-2*j) := by
  have c₀ (X : Edge N M T → Color) (w : ‖X‖ < R) :
      Costed (K j) X (chart N M T r c j (root x)) :=
    h.cost j hj (project N M T (root x)) X w
  have e := source_angle V x fit v
  have u := e.trans_lt s.room
  have p := (c₀ _ u).nonneg (11-2*j)
  have b : (1:ℝ) ≤ ((11-2*j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (11-2*j)
  have d := directionalSum_costed (10-2*j) c₀ u
  rw [show 10-2*j+1 = 11-2*j by omega] at d
  rw [polynomial_line]
  refine d.trans ((div_le_self (mul_nonneg p (by positivity)) b).trans ?_)
  exact mul_le_mul (finitePrice_bound hj (fun i => K i (11-2*i)))
    (pow_le_pow_left₀ (norm_nonneg _) e _) (by positivity) (finitePrice_nonneg ..)

theorem allowance (m : η₀ ≤ μ) (hj : j ≤ 4) :
    |rootOrder r c V j x - polynomial r c (treeDepth η₀ a) V x j| ≤
      taylorAllowance 1 η₀ ρ (2*Rect.logCost) 1 E
        (finitePrice 4 (fun i => K i (11-2*i))) a j :=
  (abs_sub_le _ _ _).trans (add_le_add (h.truncate V x s fit v m hj) (h.remainder V x s fit v hj))

end RootBounds

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
