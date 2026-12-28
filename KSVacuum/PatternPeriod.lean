import KSVacuum.StencilInverse

/-!
# Descent of the lifts and the irregular axis map to a period
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}

def cycle (u : ZMod m → ℝ) (j : ℤ) := u j

theorem cycle_period (u : ZMod m → ℝ) : Function.Periodic (cycle u) (m:ℤ) :=
  fun j => by simp [cycle]

theorem reduce_cycle [NeZero m] {f : ℤ → ℝ} (h : Function.Periodic f (m:ℤ)) (i : ℤ) :
    f (i : ZMod m).val = f i := by
  have k := (h.int_mul (i/m)).sub_eq i
  rw [ZMod.val_intCast,Int.emod_def,mul_comm]
  simpa only [Int.cast_id] using k

namespace AxisMap

structure Repeats (g : AxisMap k) (m N : ℕ) : Prop where
  knot : ∀ j, g.t (j+m) = g.t j + N
  sample : ∀ j a, g.pos (j+m) a = g.pos j a + N

namespace Repeats
variable {g : AxisMap k} (h : g.Repeats m N)

include h in
theorem cell (x : ℤ) : g.cell (x+N) = g.cell x + m := by
  obtain ⟨a,b⟩ := g.cell_spec x
  apply g.cell_eq
  · rw [h.knot]
    exact add_le_add_left a _
  rw [add_right_comm,h.knot]
  exact add_lt_add_left b _

include h in
theorem lift (u : ZMod m → ℝ) (e : Bool) :
    Function.Periodic (g.lift e (cycle u)) (N:ℤ) := by
  intro x
  cases e <;> simp only [AxisMap.lift,Bool.false_eq_true,↓reduceIte,node,edge,
    h.cell,h.knot,add_sub_add_right_eq_sub,delta,add_right_comm (g.cell x) (m:ℤ) 1,
    cycle_period u _]

include h in
theorem coefficients (j : ℤ) :
    g.α (j+m) = g.α j ∧ g.β (j+m) = g.β j := by
  unfold α β
  constructor <;> apply congrArg avg <;> funext a
  · rw [forward,h.sample,h.knot,add_sub_add_right_eq_sub,forward]
  rw [back,h.sample,show j+(m:ℤ)-1 = j-1+m by ring,h.knot,add_sub_add_right_eq_sub,back]

end Repeats
end AxisMap

theorem Pattern.repeats (s : Pattern n) (hb : 0 < b)
    (h : ∀ j : ℤ, s.p (j+b*m) = s.p j + N) :
    (s.axis hb).Repeats m N := by
  constructor
  · intro j
    dsimp only [axis]
    rw [mul_add,h]
  intro j a
  dsimp only [axis,spot]
  rw [mul_add,add_right_comm _ ((b:ℤ)*m),h,add_right_comm]

end KSVacuum.Uneven
