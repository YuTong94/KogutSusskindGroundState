import KSVacuum.AverageUpper

/-!
# The metric bounds and norm estimates used for interpolation
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}


namespace AxisMap
structure Regular (g : AxisMap k) (m N : ℕ) [NeZero m] [NeZero N] : Prop extends
    g.Repeats m N where
  pitch : ∀ j, 100 * (g.t (j+1) - g.t j) ≤ 101 * (k:ℤ)
  straight : ∀ j a, g.pos (j+1) a - g.pos j a ≥ (k:ℤ) ∧
    100 * (g.pos (j+1) a - g.pos j a) ≤ 101 * (k:ℤ)
  upper : ∀ e u, k * ∑ j, (g.read e N m u j)^2 ≤ 3 * ∑ i, u i^2

end AxisMap

namespace Pattern
variable (s : Pattern n)

theorem actual_step (i : ℤ) :
    s.p (i+b) - s.p i ≥ (↑(b*n):ℤ) ∧
    100 * (s.p (i+b) - s.p i) ≤ 101 * (↑(b*n):ℤ) := by
  have q := s.distance i b
  rw [Nat.cast_mul,mul_comm (b:ℤ)]
  exact ⟨q.1,by nlinarith [q.2,s.large]⟩

theorem regular [NeZero m] [NeZero N] (hb : 0 < b)
    (h : ∀ j : ℤ, s.p (j+b*m) = s.p j + N) : (s.axis hb).Regular m N where
  toRepeats := s.repeats hb h
  pitch j := by
    simp only [axis,mul_add,mul_one]
    exact (s.actual_step _).2
  straight j a := by
    simp only [axis,spot,mul_add,mul_one,add_sub_add_right_eq_sub,
      add_right_comm ((b:ℤ)*j) (b:ℤ)]
    exact s.actual_step _
  upper := s.read_upper hb h

end Pattern
end KSVacuum.Uneven
