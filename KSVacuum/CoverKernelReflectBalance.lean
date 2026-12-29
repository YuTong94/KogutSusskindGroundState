import KSVacuum.CoverKernelReflectPattern

/-!
# Counting the elementary gaps and balancing Hölder exponents
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

namespace Cut

variable {T J w m : ℕ} [NeZero T] [NeZero J]
  {r : ZMod J → Option Bool} (D : Cut T J (fun i => width w (r i)))

include D

theorem pattern_size : T = J + (occupied r).card * w := by
  have a := Fintype.card_congr D.order
  simp only [Fintype.card_sigma,Fintype.card_fin,ZMod.card,sum_add_distrib,
    sum_const,card_univ,smul_eq_mul,mul_one] at a
  have b : (∑ i, width w (r i)) = (occupied r).card * w := by
    rw [← smul_eq_mul,← sum_const,occupied,sum_filter]
    apply sum_congr rfl
    intro i _
    cases r i <;> rfl
  omega

theorem pattern_balance :
    ((occupied r).card:ℝ)/((T:ℝ)/(w+1)) + ((J-(occupied r).card:ℕ):ℝ)/T = 1 := by
  have l : (occupied r).card ≤ J := (card_le_univ _).trans_eq (ZMod.card _)
  have a : (T:ℝ) = J + (occupied r).card * (w:ℝ) := by exact_mod_cast D.pattern_size
  rw [Nat.cast_sub l,div_div_eq_mul_div,← add_div,div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne T) : (T:ℝ) ≠ 0)]
  linarith only [a]

theorem pattern_long [NeZero m] (g : ((2*m:ℕ):ℝ) ≤ (T:ℝ)/(w+1)) : 1 < J := by
  have u : (2:ℝ) ≤ (T:ℝ)/(w+1) :=
    (show (2:ℝ) ≤ ((2*m:ℕ):ℝ) by exact_mod_cast Nat.le_mul_of_pos_right 2 (NeZero.pos m)).trans g
  have h : 2*(w+1) ≤ T := by exact_mod_cast (le_div_iff₀ (by positivity)).mp u
  by_contra! b
  have l : (occupied r).card ≤ J := (card_le_univ _).trans_eq (ZMod.card _)
  have d := Nat.mul_le_mul_right w (l.trans b)
  have v := D.pattern_size
  omega

end Cut

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
