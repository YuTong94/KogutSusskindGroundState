import KSVacuum.VarianceRootForwardCost

/-!
# Dimension free mixed derivative estimates for the log Jacobian representatives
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
variable {I : Type} [Fintype I] {x : I → ℝ} {T : E → (I → ℝ) → ℝ}

variable {G : Hessian.Grid I} {k : ℕ} {V α c U R : ℝ}
  (a : MixedChart G A α c U V R D k K L T)
  (e : z ∈ ball 0 A) (b : x ∈ ball 0 (R/2)) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)

open Matrix
open scoped MatrixOrder
namespace MixedChart

def principalLogCost (A R : ℝ) (K L : ℕ → ℝ) (V α c U : ℝ) (k : ℕ) :=
  opLogCost (averageCost A R K L) V α c (2*U) k

def correctionCost (A R : ℝ) (K L : ℕ → ℝ) (V α c U : ℝ) (k : ℕ) :=
  opCorrectionCost (principalCost A R K L V α c U k) (differentialCost A R K L V α c U k)
    (2*rootCost V α c (2*U) k)

def entryCost (A R : ℝ) (K L : ℕ → ℝ) (V α c U : ℝ) (k n : ℕ) :=
  |(1/2 : ℝ)| * principalLogCost A R K L V α c U k n + correctionCost A R K L V α c U k n

attribute [local irreducible] principalCost differentialCost averageCost opLogCost opCorrectionCost

variable [DecidableEq I]
include a e b

theorem logarithm :
    Costed (principalLogCost A R K L V α c U k) (z,x)
      (fun y => linear (cfc log (averaged R (T y.1) y.2))) := by
  have q := (a.well z e).averaged_family
  exact op_log_cost (Q := fun y : E × (I → ℝ) => averaged R (T y.1) y.2)
    q.geometry q.volume (q.control _ (ball_subset_closedBall b))
    (isOpen_ball.prod isOpen_ball) ⟨e,b⟩ (fun _ h => (a.average h.1 h.2).smooth)
    (fun _ h => (a.well _ h.1).averaged_family.definite (ball_subset_closedBall h.2))
    (a.average e b)

theorem correction :
    Costed (correctionCost A R K L V α c U k) (z,x)
      (fun y => linear (logCorrection (CFC.sqrt (averaged R (T y.1) y.2))
        (jacD (chart (averaged R (T y.1))) y.2))) := by
  have q := (a.well z e).averaged_family
  exact op_correction_cost
    (Q := fun y : E × (I → ℝ) => CFC.sqrt (averaged R (T y.1) y.2))
    (P := fun y : E × (I → ℝ) => jacD (chart (averaged R (T y.1))) y.2)
    (isOpen_ball.prod isOpen_ball) ⟨e,b⟩ (fun _ h => (a.principal h.1 h.2).smooth)
    (a.principal e b) (fun _ h => (a.differential h.1 h.2).smooth) (a.differential e b)
    (mul_nonneg (by norm_num) (q.center.rootCost_nonneg q.volume k))
    (fun _ h _ ht => a.segment_lower h.1 h.2 ht)

theorem diagonal (i : I) :
    Costed (entryCost A R K L V α c U k) (z,x)
      (fun y => chartEntry (averaged R (T y.1)) i y.2) :=
  (((a.logarithm e b).matrix_entry i i).smul (1/2:ℝ) le_rfl).add
    ((a.correction e b).matrix_entry i i)

end MixedChart

end KSVacuum.Perturbed.Variance.Roots
