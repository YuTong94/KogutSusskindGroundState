import KSVacuum.RectGaugeLinear
import KSVacuum.HessianChartFrame

/-!
# Changing the frame never mixes edges and costs at most three in each absolute sum
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open StarBlock Atlas.ArrayChart
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (s : P.Star) (a : P.Slot) (e : P.Residual) (j : Fin 6)
  (w : Window k) (y : P.Residual → Color)
open TreeChart TreeChart.Series Hessian.Coordinates Metric
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {d : ℕ} {g f : Uneven.AxisMap d} {c α γ J K σ A : ℝ}
  {D : Responses g f c} {G : Entries} (s₀ : Series.Admissible G α A) (p : 0 < α)
  (a₀ : Assignment D γ J K) (lγ : 0 < γ) (t : ClassicalSymmetry G) (b : Curvature V w.parent)
  (u : P.Scalar → ℝ)
variable (i i' : P.Scalar) {E : ℝ} {f₀ f₁ : (P.Scalar → ℝ) → ℝ}

theorem sparse (a : P.Scalar) (t : a.1 ≠ i.1) : P.colourFrame H (axis i) a = 0 := by
  have d : P.bundle (axis i) a.1 = 0 := by
    funext j
    have e : (a.1,j) ≠ i := fun q => t (show (a.1,j).1 = i.1 from congrArg Prod.fst q)
    simp [bundle_at,axis_at,e]
  change P.moved H (P.bundle (axis i)) a.1 a.2 = 0
  rw [moved,d,map_zero]
  rfl

theorem colour_support (a : P.Scalar) (t : P.colourFrame H (axis i) a ≠ 0) :
    P.location a = P.location i :=
  congrArg P.address (Classical.byContradiction fun h => t (P.sparse H i a h))

theorem colour_entry (a : P.Scalar) : |P.colourFrame H (axis i) a| ≤ 1 := by
  have h := single_le_sum (s := univ) (f := fun j => (P.colourFrame H (axis i) j)^2)
    (fun _ _ => sq_nonneg _) (mem_univ a)
  rw [P.orthogonal] at h
  have e : ∑ j, (axis i j)^2 = 1 := by
    rw [sum_eq_single i]
    · simp [axis_at]
    · intro b _ t
      simp [axis_at,t]
    simp
  rw [e] at h
  nlinarith [sq_abs (P.colourFrame H (axis i) a)]

theorem colour_sum : ∑ a, |P.colourFrame H (axis i) a| ≤ 3 := by
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single i.1]
  · refine le_trans (sum_le_sum fun j _ => P.colour_entry H i (i.1,j)) ?_
    simp
  · intro e _ h
    exact sum_eq_zero (fun j _ => by rw [P.sparse H i (e,j) h,abs_zero])
  simp

theorem column_bound {G : P.Scalar → ℝ} (c : 0 ≤ E)
    (e : ∀ j, P.location j = P.location i → |G j| ≤ E) :
    |∑ j, G j * P.colourFrame H (axis i) j| ≤ 3 * E := by
  refine le_trans (abs_sum_le_sum_abs _ _) (le_trans ?_
    (mul_le_mul_of_nonneg_right (P.colour_sum H i) c))
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [abs_mul,mul_comm]
  by_cases h : P.colourFrame H (axis i) j = 0
  · rw [h,abs_zero,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (e j (P.colour_support H i j h)) (abs_nonneg _)

end KSVacuum.Haar.Forest.Rect.Mesh
