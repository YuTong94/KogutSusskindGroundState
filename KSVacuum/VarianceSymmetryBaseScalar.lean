import KSVacuum.VarianceSymmetryEntryCompare
import KSVacuum.VarianceRootRepeatedScalar

/-!
# An order comparison controls the scalar constant on each fixed base torus
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}

namespace MeshTiling
variable (h : MeshTiling P Q)

variable [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
variable [NeZero N'] [NeZero M'] [NeZero T'] [NeZero n'] [NeZero m'] [NeZero l']

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {d X Y : ℕ} {g f : Uneven.AxisMap d} {c B β γ α J A δ σ : ℝ}
    {D : Responses g f c} {G : Entries}
    (w : Window k) (V : Edge n m l → GroupQ)

variable {R μ ν E U : ℝ} {K : ℕ → ℕ → ℝ}
  {L L' S : ℕ}

variable {a b r O F H : ℕ}
    [NeZero a] [NeZero b] [NeZero r] [NeZero O] [NeZero F] [NeZero H]
    (P₀ : Mesh k O F H a b r) {z : ℝ}

theorem scalar_close (s : h.ValuesClose w α A γ J B D G δ S ν U)
    (p : 0 < μ) (u : 0 < ν) (e : 0 < δ) (hz : 0 < z) (uz : z ≤ 1) :
    |P₀.repeatedScalar P w α A γ J B D G z - P₀.repeatedScalar Q w α A γ J B D G z| ≤
      4*|U| * Fintype.card (Vert a b r) / z * exp (-replicationRate μ ν * S) := by
  have c (v : Energy.Lattice) (i : ℕ) (hi : i ≤ 3) :
      |P.parentCoefficient w α A γ J B D G 1 i (project n m l v) -
        Q.parentCoefficient w α A γ J B D G 1 i (project n' m' l' v)| ≤ U * exp (-ν*S) :=
    s v (i+1) (by omega) 1 ((trivial n m l).mono e.le)
  refine (P₀.repeatedScalar_estimate P Q w hz uz c).trans ?_
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (replicationRate_le p u)) (Nat.cast_nonneg S)))
    (by positivity)

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
