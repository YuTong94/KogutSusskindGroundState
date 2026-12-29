import KSVacuum.RegularUpperHolderMarked
import KSVacuum.RegularUpperHolderReal
import KSVacuum.RegularUpperHolderCount

/-!
# Cyclic trace bound for a subset of reflected marked strips
-/

noncomputable section
open Filter Topology Real Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace Schatten
variable {I : Type} [Fintype I] [DecidableEq I]

open CircleLog (cx cx_star cx_apply)
variable {A B X : Matrix I I ℝ} {t b : ℝ}

theorem compressed_trace (m L : ℕ) [NeZero m] [NeZero L] {J : ℕ} [NeZero J]
    (S : Finset (ZMod J)) {p : ℝ} (g : ((2*m:ℕ):ℝ) ≤ p)
    (balance : (S.card:ℝ)/p + ((J-S.card:ℕ):ℝ)/L = 1)
    {K : Matrix I I ℝ} (k : K.PosSemidef) {F : ZMod J → Matrix I I ℝ}
    (s : ∀ i ∈ S, F i = A ∨ F i = Aᵀ) (r : ∀ i ∉ S, F i = K) :
    MicroSlice.cycleTrace F ≤ markedMass A m ^ ((S.card:ℝ)/((2*m:ℕ):ℝ)) *
      (K ^ L).trace ^ (((J-S.card:ℕ):ℝ)/L) := by
  rw [← split_price S (marked_nonneg A m) (k.pow L).trace_nonneg]
  have d : 0 < p := lt_of_lt_of_le (Nat.cast_pos.mpr (NeZero.pos (2*m))) g
  refine cyclic_holder (t := fun i => if i ∈ S then 1/p else 1/(L:ℝ)) ?_ ?_
    ((split_weight S p L).trans balance)
  · intro i
    by_cases e : i ∈ S
    · rw [ite_eq_left e,ite_eq_left e]
      rcases s i e with h|h
      · rw [h]
        exact marked_factor _ m g
      rw [h,← marked_flip A m]
      exact marked_factor _ m g
    rw [ite_eq_right e,ite_eq_right e,r i e]
    exact positive_factor k L
  intro i
  split <;> positivity

end Schatten

end KSVacuum.Haar.Forest.Rect.Mesh
