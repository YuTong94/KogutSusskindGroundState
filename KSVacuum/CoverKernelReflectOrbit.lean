import KSVacuum.CoverKernelReflectBoundaries
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Cyclic order of all retained boundaries by the first-return map
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

namespace Sparse
open Function

theorem enumerate {X : Type} (f : X → X) (a : X)
    (reach : ∀ u v, ∃ d : ℕ, f^[d] u = v) :
    ∃ J : ℕ, NeZero J ∧ ∃ e : ZMod J ≃ X, ∀ i, e (i+1) = f (e i) := by
  obtain ⟨d,h⟩ := reach (f a) a
  have r : IsPeriodicPt f (d+1) a := by
    change f^[d+1] a = a
    rw [iterate_succ_apply,h]
  let : NeZero (minimalPeriod f a) := ⟨(r.minimalPeriod_pos (by omega)).ne'⟩
  let e (i : ZMod (minimalPeriod f a)) := f^[i.val] a
  have b : Function.Bijective e := by
    constructor
    · intro i j t
      exact ZMod.val_injective _ ((iterate_eq_iterate_iff_of_lt_minimalPeriod i.val_lt j.val_lt).mp t)
    intro v
    obtain ⟨n,g⟩ := reach a v
    refine ⟨↑n,?_⟩
    unfold e
    rw [ZMod.val_natCast,iterate_mod_minimalPeriod_eq,g]
  refine ⟨_,inferInstance,Equiv.ofBijective e b,fun i => ?_⟩
  change f^[(i+1).val] a = f (f^[i.val] a)
  rw [show i+1 = (↑(i.val+1) : ZMod (minimalPeriod f a)) by
    rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val],
    ZMod.val_natCast,iterate_mod_minimalPeriod_eq,iterate_succ_apply']

variable {I : Type} {T w : ℕ} {x : I → ZMod T}

theorem skip {y : ZMod T} {d : ℕ} (v : boundary x w) (hd : 0 < d) (e : v.val = y + ↑d) :
    size x w y < d := by
  by_cases h : y ∈ Set.range x
  · rw [size,ite_eq_left h]
    obtain ⟨i,rfl⟩ := h
    by_contra! c
    exact v.property i (d-1) (by omega) (by rw [Nat.sub_add_cancel hd]; exact e)
  rw [size,ite_eq_right h]
  exact hd

variable (p : Function.Injective (fun u : I × Fin (w+1) => x u.1 + ↑u.2.val))

def move (u : boundary x w) : boundary x w :=
  ⟨u.val + ↑(size x w u.val+1),next_boundary p u.property⟩

theorem travel_nat (u v : boundary x w) (d : ℕ) (e : v.val = u.val + ↑d) :
    ∃ n : ℕ, (move p)^[n] u = v := by
  induction d using Nat.strong_induction_on generalizing u with
  | ind d ih =>
    by_cases z : d = 0
    · subst d
      rw [Nat.cast_zero,add_zero] at e
      exact ⟨0,Subtype.ext e.symm⟩
    have t := skip v (Nat.pos_of_ne_zero z) e
    let k := size x w u.val + 1
    have b : v.val = (move p u).val + ↑(d-k) := by
      change v.val = u.val + ↑k + ↑(d-k)
      rw [add_assoc,← Nat.cast_add,Nat.add_sub_of_le t,e]
    obtain ⟨n,l⟩ := ih (d-k) (by unfold k; omega) _ b
    exact ⟨n+1,by rw [iterate_succ_apply,l]⟩

theorem travel [NeZero T] (u v : boundary x w) :
    ∃ n : ℕ, (move p)^[n] u = v :=
  travel_nat p u v (v.val-u.val).val (by rw [ZMod.natCast_zmod_val]; abel)

end Sparse

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
