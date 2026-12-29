import KSVacuum.RegularUpperTailThree
import KSVacuum.RegularUpperTailPowers

/-!
# The repeated-array bound for arbitrary positive rectangular counts
-/

noncomputable section
open Real Finset
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace RepeatedArray
variable {Z Z₁ Z₂ Z₃ M M₁ M₂ M₃ p₁ p₂ p₃ : ℝ}
  {X Y A B C D P Q E F G K a b c : ℝ}

variable {x y z m n l : ℕ}

/-- One direction at its current transverse dimensions. The last condition
is the unnormalized trace estimate with the unmarked gaps retained. -/
structure AxisStep (M Z M₁ Z₁ p : ℝ) (m x : ℕ) (K : ℝ) : Prop where
  positive : 0 < Z
  next : 0 < Z₁
  marked : 0 ≤ M₁
  count : 0 < x
  fits : m ≤ p
  length : p/2 ≤ x
  error : correction Z Z₁ p x ≤ K
  strip : M ≤ M₁ ^ ((m:ℝ)/x) * Z ^ (1-(m:ℝ)/p)

variable (u : AxisStep M Z M₁ Z₁ p₁ m x K) (v : AxisStep M₁ Z₁ M₂ Z₂ p₂ n y K)
  (w : AxisStep M₂ Z₂ M₃ Z₃ p₃ l z K) (k : 0 ≤ K)
include u v w k

theorem array :
    M/Z ≤ exp (14*K) * (M₃/Z₃) ^ (((m*n*l : ℕ):ℝ) / (x*y*z : ℕ)) := by
  have a : 0 < (x:ℝ) := by exact_mod_cast u.count
  have b : 0 < (y:ℝ) := by exact_mod_cast v.count
  have c : 0 < (z:ℝ) := by exact_mod_cast w.count
  have r := three (div_nonneg u.marked u.next.le) (div_nonneg v.marked v.next.le)
    (div_nonneg w.marked w.next.le)
    (fraction (Nat.cast_nonneg _) u.fits a u.length)
    (fraction (Nat.cast_nonneg _) v.fits b v.length)
    (fraction (Nat.cast_nonneg _) w.fits c w.length) u.error v.error w.error k
    (normalize u.positive u.next a u.marked u.strip)
    (normalize v.positive v.next b v.marked v.strip)
    (normalize w.positive w.next c w.marked w.strip)
  simpa only [Nat.cast_mul,div_mul_div_comm] using r

theorem marked (p : 0 ≤ P) (a : 0 < m*n*l) (b : M₃/Z₃ ≤ P ^ (x*y*z)) :
    M/Z ≤ (exp (14*K) * P) ^ (m*n*l) :=
  repeated_bound (div_nonneg w.marked w.next.le) p (Nat.mul_pos (Nat.mul_pos u.count v.count)
    w.count) a (by positivity) b (array u v w k)

end RepeatedArray

end KSVacuum.Haar.Forest.Rect.Mesh
