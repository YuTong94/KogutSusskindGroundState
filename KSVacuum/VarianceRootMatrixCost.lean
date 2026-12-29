import KSVacuum.VarianceRootOperatorInverse
import KSVacuum.VarianceRootIntegration

/-!
# Dimension independent operator bounds for the matrix paths
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates
variable {E F H Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {z : E} {n r : ℕ}
  {u v : E → F} {p : E → H} {f g : E → ℝ}
  {K L M : ℕ → ℝ} {A B C D : ℝ}
open Matrix
open scoped MatrixOrder
variable {I : Type} [Fintype I] {Q P : E → Mat I} {S : Set E}

abbrev Op (I : Type) [Fintype I] := (I → ℝ) →L[ℝ] (I → ℝ)

def readOp (i j : I) : Op I →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.apply ℝ (I → ℝ) (axis j) : Op I →L[ℝ] (I → ℝ))

theorem read_linear (Q : Mat I) (i j : I) : readOp i j (linear Q) = Q i j := by
  change (Q *ᵥ axis j) i = _
  simp [mulVec,dotProduct,axis_at]

theorem read_norm (i j : I) : ‖readOp i j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro T
  rw [one_mul]
  exact (norm_le_pi_norm (T (axis j)) i).trans ((T.le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (axis_norm _)))

theorem op_ext {A B : Op I} (e : ∀ i j, readOp i j A = readOp i j B) : A = B := by
  ext y i
  let T : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change (T.comp A) y = (T.comp B) y
  rw [← linear_sum,← linear_sum (T.comp B)]
  exact sum_congr rfl fun j _ => congrArg (fun a => a*y j) (e i j)

theorem op_id [DecidableEq I] : linear (1 : Mat I) = ContinuousLinearMap.id ℝ _ := by
  ext y i
  rw [linear_apply,one_mulVec]
  rfl

theorem op_add (H D : Mat I) : linear (H+D) = linear H + linear D := by
  apply ContinuousLinearMap.ext
  intro y
  rw [linear_apply,add_mulVec]
  rfl

theorem op_scale (t : ℝ) (H : Mat I) : linear (t • H) = t • linear H := by
  apply ContinuousLinearMap.ext
  intro y
  rw [linear_apply,smul_mulVec]
  rfl

theorem op_mul (H D : Mat I) : linear (H*D) = (linear H).comp (linear D) := by
  apply ContinuousLinearMap.ext
  intro y
  rw [linear_apply,← mulVec_mulVec]
  rfl

theorem op_integral {U : ℝ → Mat I}
    (e : ContinuousOn (fun t => linear (U t)) (Set.uIcc 0 1)) :
    linear (Hessian.integral U) = ∫ t in (0:ℝ)..1, linear (U t) := by
  apply op_ext
  intro i j
  rw [read_linear,← (readOp i j).intervalIntegral_comp_comm e.intervalIntegrable]
  simp only [Hessian.integral,Matrix.of_apply,read_linear]

theorem Costed.matrix_entry (a : Costed K z (fun y => linear (Q y))) (i j : I) :
    Costed K z (fun y => Q y i j) :=
  (a.post (readOp i j) (read_norm ..)).replace (Eventually.of_forall fun _ => (read_linear ..).symm)

theorem cost_integral {U : E → ℝ → Mat I} (s : IsOpen S) (e : z ∈ S)
    (a : IntegrableFamily S (fun y t => linear (U y t)))
    (v : ∀ t ∈ Set.Icc (0:ℝ) 1, Costed K z (fun y => linear (U y t))) :
    Costed K z (fun y => linear (Hessian.integral (U y))) := by
  apply (a.costed s e v).replace
  filter_upwards [s.mem_nhds e] with y hy
  apply op_integral
  rw [Set.uIcc_of_le zero_le_one]
  intro t ht
  exact ((a y hy t ht).comp (f := fun t => (y,t)) t
    (contDiffAt_const.prodMk contDiffAt_id)).continuousAt.continuousWithinAt

end KSVacuum.Perturbed.Variance.Roots
