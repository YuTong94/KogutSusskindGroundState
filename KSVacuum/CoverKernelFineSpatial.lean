import KSVacuum.SpatialEvents

/-!
# Adjacent spatial readouts on the original plan
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Slices

variable {N K M m j i : ℕ} (hm : 1 < m)

theorem at_current (r : Plan N M) (U : Links) : r.atSize U N = U := by
  cases r <;> simp [Plan.atSize]

include hm in
theorem strict_count (h : i < j) : 32*m^i < 32*m^j :=
  Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hm h) (by decide)

include hm in
theorem count_lt (room : 32*m ≤ N) :
    32*m^Plan.levels m N < N :=
  (lt_mul_of_one_lt_left (by positivity) hm).trans_le (Plan.first_size m hm room).1

theorem read_first (room : 32*m ≤ N) (g : KSVacuum.Grid N K)
    (r : K = 32*m^Plan.levels m N) (U : Links) :
    (Plan.manuscript m hm N).2.atSize U K = g.block Profile.exactRule U := by
  subst K
  rw [Plan.manuscript,dite_eq_left room]
  change (Plan.step g (Plan.regular m hm (Plan.levels m N))).atSize U _ = _
  rw [Plan.atSize,ite_eq_right (count_lt hm room).ne,at_current]

theorem read_regular (e : i < j)
    (g : KSVacuum.Grid (32*m^(i+1)) (32*m^i)) (U : Links) :
    (Plan.regular m hm j).atSize U (32*m^i) =
      g.block Profile.exactRule ((Plan.regular m hm j).atSize U (32*m^(i+1))) := by
  induction j generalizing U with
  | zero => omega
  | succ j ih =>
    let s : KSVacuum.Grid (32*m^(j+1)) (32*m^j) :=
      ⟨by positivity,(strict_count hm (Nat.lt_succ_self j)).le⟩
    let r := Plan.regular m hm j
    change (Plan.step s r).atSize U _ = g.block _ ((Plan.step s r).atSize U _)
    rw [Plan.atSize,ite_eq_right (strict_count hm e).ne,Plan.atSize]
    rcases (Nat.le_of_lt_succ e).eq_or_lt with h|h
    · subst j
      rw [ite_eq_left rfl,at_current]
    rw [ite_eq_right (strict_count hm (Nat.succ_lt_succ h)).ne]
    exact ih h _

end KSVacuum.Haar.Forest.Rect.Slices
