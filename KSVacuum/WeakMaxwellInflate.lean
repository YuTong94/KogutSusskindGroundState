import KSVacuum.WeakMaxwellCharges
import KSVacuum.WeakMaxwellRecover

/-!
# A finite order closing rotation gives an ordinary periodic problem
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open Oscillator.Colour
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable {k N M T n m l : ℕ}
variable {q : ℕ} {Ω : GroupQ} (h : Ω^q = 1)

def inflate (q : ℕ) (Ω : GroupQ) (A : Edge N M T → ℍ) : Edge N M (T*q) → ℍ :=
  restrictField N M (T*q) (unfoldField Ω A)

theorem periodic_recover [NeZero N] [NeZero M] [NeZero T] {W : Index → ℍ}
    (w : Winding N M T 1 W) : periodize (restrictField N M T W) = W := by
  rw [← unwind_first]
  exact Winding.recover _ _ w

theorem restrict_periodize [NeZero N] [NeZero M] [NeZero T] (A : Edge N M T → ℍ) :
    restrictField N M T (periodize A) = A := by
  rw [← unwind_first]
  exact restrict_unfold A 1

theorem periodize_injective [NeZero N] [NeZero M] [NeZero T] :
    Function.Injective (periodize (N := N) (M := M) (T := T)) :=
  Function.LeftInverse.injective (restrict_periodize (N := N) (M := M) (T := T))

theorem inflate_skew {A : Edge N M T → ℍ} (sk : Linearized.Skew A) :
    Linearized.Skew (inflate q Ω A) := by
  intro i
  rw [inflate,restrictField,unfoldField,turn_re]
  exact sk _

variable [NeZero N] [NeZero M] [NeZero T] [NeZero q]

theorem inflate_bound (A : Edge N M T → ℍ) : ‖inflate q Ω A‖ ≤ ‖A‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => unfold_norm Ω A _

omit [NeZero N] [NeZero M] [NeZero T] [NeZero q] in
include h in
theorem turn_period (d : ℤ) : Ω ^ ((q:ℤ) * d) = 1 := by
  rw [zpow_mul,zpow_natCast,h,one_zpow]

include h
theorem periodize_inflate (A : Edge N M T → ℍ) :
    periodize (inflate q Ω A) = unfoldField Ω A := by
  refine periodic_recover ?_
  intro d e
  have p : Energy.stride (T*q) N M d = Energy.stride T N M ((q:ℤ)*d.1,d.2) := by
    simp only [Energy.stride,Nat.cast_mul]
    congr 1
    ring
  rw [p,winding A Ω _ e,one_zpow,turn_one,turn_period h d.1,turn_one]

theorem shrink_inflate (A : Edge N M T → ℍ) :
    restrictField N M T (periodize (inflate q Ω A)) = A := by
  rw [periodize_inflate h,restrict_unfold]

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
