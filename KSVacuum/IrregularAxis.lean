import KSVacuum.TentSlope

/-!
# An arbitrary pattern of the two first lengths on the cover

The nominal step k is the first nominal pitch n times the accumulated
uniform pitch b. The random fine index combines the two tent draws.
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

structure AxisMap (k : ℕ) where
  admissible : k = 1 ∨ 100 ≤ k
  t : ℤ → ℤ
  span : ∀ j, t (j+1) - t j ∈ Set.Icc (k:ℤ) (2*k)
  pos : ℤ → Draw k → ℤ
  inside : ∀ j a, pos j a ∈ Set.Ioo (t (j-1)) (t (j+1))
  close : ∀ j a, 100 * |pos j a - t j - shift a| ≤ (k:ℤ)

theorem AxisMap.large (g : AxisMap k) : 1 ≤ k := by
  have := g.admissible
  omega

structure Pattern (n : ℕ) where
  large : 100 ≤ n
  p : ℤ → ℤ
  step : ∀ i, p (i+1) - p i = n ∨ p (i+1) - p i = (n:ℤ)+1

namespace Pattern

def actual {M : ℕ} (s : Grid N M) (h : 100 ≤ s.pitch) : Pattern s.pitch :=
  ⟨h,s.knot,s.knot_step⟩

variable (s : Pattern n)

theorem distance (i : ℤ) (b : ℕ) :
    s.p (i+b) - s.p i ∈ Set.Icc ((n:ℤ)*b) (((n:ℤ)+1)*b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have a := s.step (i+b)
    rw [Nat.cast_succ,← add_assoc,mul_add,mul_one,mul_add,mul_one]
    obtain ⟨l,u⟩ := ih
    exact ⟨by omega,by omega⟩

theorem apart (h : i < j) : (n:ℤ) ≤ s.p j - s.p i := by
  have a := (s.distance i (j-i).toNat).1
  rw [show i + ((j-i).toNat:ℤ) = j by omega] at a
  exact le_trans (le_mul_of_one_le_right (by omega) (by omega)) a

theorem discrepancy (i x : ℤ) : |s.p (i+x) - s.p i - (n:ℤ)*x| ≤ |x| := by
  rcases le_total 0 x with h|h
  · have a := s.distance i x.toNat
    rw [Int.toNat_of_nonneg h,add_mul,one_mul] at a
    rw [abs_of_nonneg h,abs_le]
    exact ⟨by linarith [a.1],by linarith [a.2]⟩
  have a := s.distance (i+x) (-x).toNat
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ -x),add_neg_cancel_right,add_mul,one_mul,mul_neg] at a
  rw [abs_of_nonpos h,abs_le]
  exact ⟨by linarith [a.2],by linarith [a.1]⟩

end Pattern
end KSVacuum.Uneven
