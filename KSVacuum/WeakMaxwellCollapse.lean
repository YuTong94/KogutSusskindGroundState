import KSVacuum.WeakMaxwellCyclic
import KSVacuum.WeakMaxwellInvariant

/-!
# Rotation averaging followed by restriction to one physical period
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}
variable {d X Y : ℕ} {g f : Uneven.AxisMap d} {c γ J K B β : ℝ} {D : Responses g f c}
variable {q : ℕ} (T : ℕ) (Ω : GroupQ) (j : ℤ) (A : Edge N M (T*q) → ℍ)
variable [NeZero q]

def downstairs := restrictField N M T (periodize (orbitMean T Ω A))

theorem mean_winding (h : Ω^q = 1) :
    Winding N M T Ω (periodize (orbitMean T Ω A)) := by
  intro d e
  have r : Energy.offset (Energy.stride T N M d) e =
      Energy.offset (Energy.stride (T*q) N M (0,d.2))
        (Energy.offset (periodMove T N M d.1) e) := by
    simp [periodMove,Energy.offset,Energy.stride]
  have a := roll_covariant T Ω d.1 (orbitMean T Ω A) e
  rw [roll_mean T Ω d.1 A h] at a
  rw [r,periodize_shift,a]

theorem mean_skew (sk : Linearized.Skew A) : Linearized.Skew (orbitMean T Ω A) := by
  intro e
  have u (i : ZMod q) : projectReal (roll T Ω i.val A e) = 0 := by
    simp [projectReal]
    exact roll_skew T Ω _ A sk e
  have r : projectReal (orbitMean T Ω A e) = 0 := by
    simp only [orbitMean,avg,Pi.smul_apply,Finset.sum_apply,map_smul,map_sum,u,sum_const_zero,
      smul_zero]
  simpa [projectReal] using congrArg (fun a : ℍ => a.re) r

theorem downstairs_skew (sk : Linearized.Skew A) : Linearized.Skew (downstairs T Ω A) :=
  fun _ => mean_skew T Ω A sk _

variable [NeZero N] [NeZero M] [NeZero T]

theorem lift_downstairs (h : Ω^q = 1) :
    inflate q Ω (downstairs T Ω A) = orbitMean T Ω A := by
  rw [inflate,downstairs,Winding.recover _ _ (mean_winding T Ω A h),restrict_periodize]

theorem downstairs_bound : ‖downstairs T Ω A‖ ≤ ‖A‖ := by
  have b : ‖orbitMean T Ω A‖ ≤ ‖A‖ :=
    norm_avg_le _ _ fun i => roll_bound T Ω i.val A
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ =>
    (norm_le_pi_norm (orbitMean T Ω A) _).trans b

theorem mean_total (s : Valid D N M) (sk : Linearized.Skew A) :
    leading D (orbitMean T Ω A) ≤ leading D A :=
  average_bound s _ fun i => (leading_roll T Ω i.val A s sk).le

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
