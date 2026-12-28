import KSVacuum.KnotInterpolation
import KSVacuum.CycleGradient

/-!
# Descent to periodic nodal and edge values
-/

noncomputable section
open Finset
namespace KSVacuum.Uneven

variable {n k b m N : ℕ} {x y i j : ℤ}


namespace AxisMap
variable (g : AxisMap k)

def interp (e : Bool) (m N : ℕ) : (ZMod m → ℝ) →ₗ[ℝ] (ZMod N → ℝ) where
  toFun u i := g.fill e (cycle u) i.val
  map_add' u v := by
    ext i
    cases e <;> simp only [fill,Bool.false_eq_true,↓reduceIte,cycle,delta,Pi.add_apply] <;> ring
  map_smul' a u := by
    ext i
    cases e <;> simp only [fill,Bool.false_eq_true,↓reduceIte,cycle,delta,Pi.smul_apply,
      smul_eq_mul,RingHom.id_apply] <;> ring

namespace Repeats
variable {g} (h : g.Repeats m N)
include h

theorem fill_period (e : Bool) (u : ZMod m → ℝ) :
    Function.Periodic (g.fill e (cycle u)) (N:ℤ) := by
  intro x
  simp only [fill,h.cell,fraction,width,h.knot,delta,add_right_comm (g.cell x) (m:ℤ) 1,
    cycle_period u _,add_sub_add_right_eq_sub]

theorem interp_cycle [NeZero N] (e : Bool) (u : ZMod m → ℝ) :
    cycle (g.interp e m N u) = g.fill e (cycle u) := by
  funext i
  exact reduce_cycle (h.fill_period e u) _

theorem interp_gradient [NeZero N] (u : ZMod m → ℝ) :
    g.interp true m N (diff 1 u) = diff k (g.interp false m N u) := by
  funext i
  have q := congrFun (diff_cycle k (g.interp false m N u)) (i.val:ℤ)
  rw [h.interp_cycle] at q
  change g.fill true (cycle (diff 1 u)) i.val = _
  rw [diff_cycle]
  simp only [Nat.cast_one,one_mul,fill_gradient]
  simpa only [cycle,Int.cast_natCast,ZMod.natCast_zmod_val] using q.symm

theorem L_period {u : ℤ → ℝ} (a : Function.Periodic u (N:ℤ)) :
    Function.Periodic (g.L u) (m:ℤ) := by
  intro j
  simp only [L,segment,add_right_comm j (m:ℤ) 1,h.sample,add_sub_add_right_eq_sub,
    add_right_comm _ (N:ℤ) (_:ℕ),a _]

theorem cover_read [NeZero m] (e : Bool) (u : ZMod N → ℝ) :
    cycle (g.read e N m u) = g.sample e (cycle u) := by
  cases e
  · exact h.cover_M u
  funext j
  exact reduce_cycle (h.L_period (cycle_period u)) _

end Repeats
end AxisMap
end KSVacuum.Uneven
