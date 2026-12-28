import KSVacuum.HaarFrame

/-!
# Integrating the independent gauges of a rooted forest level by level

The link attached to v points from v towards its parent. Its ordered
product to the anchor is the restoring gauge.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace KSVacuum.Haar.Forest

variable {V G I : Type} [Group G]

structure Tree (V : Type) where
  p : V → V
  d : V → ℕ
  drop : ∀ v, d v ≠ 0 → d (p v) < d v

namespace Tree
variable (t : Tree V)

abbrev Inside := {v : V // t.d v ≠ 0}

def extend (u : t.Inside → G) (v : V) := if h : t.d v ≠ 0 then u ⟨v,h⟩ else 1

def update (n : ℕ) (u : t.Inside → G) : t.Inside → G :=
  fun i => if t.d i.val = n+1 then u i * t.extend u (t.p i.val) else u i

def flow : ℕ → (t.Inside → G) → (t.Inside → G)
  | 0 => id
  | n+1 => t.update n ∘ flow n

theorem stable (u : t.Inside → G) (v : t.Inside) {n : ℕ} (h : t.d v.val ≤ n) :
    t.flow n u v = t.flow (t.d v.val) u v := by
  induction n,h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [flow,Function.comp_apply,update,ite_eq_right (by omega),ih]

theorem untouched (u : t.Inside → G) (v : t.Inside) {n : ℕ} (h : n < t.d v.val) :
    t.flow n u v = u v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [flow,Function.comp_apply,update,ite_eq_right (by omega),ih (by omega)]

def gauge (u : t.Inside → G) (v : V) := t.extend (t.flow (t.d v) u) v

theorem at_root (u : t.Inside → G) (v : V) (h : t.d v = 0) : t.gauge u v = 1 := by
  simp [gauge,extend,h]

theorem at_step (u : t.Inside → G) (v : t.Inside) :
    t.gauge u v.val = u v * t.gauge u (t.p v.val) := by
  obtain ⟨n,q⟩ := Nat.exists_eq_succ_of_ne_zero v.property
  rw [gauge,extend,dite_eq_left v.property]
  change t.flow (t.d v.val) u v = _
  rw [q,flow,Function.comp_apply,update,ite_eq_left q,t.untouched u v (by omega)]
  have b := t.drop _ v.property
  congr 1
  unfold gauge extend
  split
  · exact t.stable u _ (show t.d (t.p v.val) ≤ n by omega)
  rfl

theorem fixed (u : t.Inside → G) (v : t.Inside) :
    (t.gauge u v.val)⁻¹ * u v * t.gauge u (t.p v.val) = 1 := by
  rw [mul_assoc,← t.at_step,inv_mul_cancel]

end Tree
end KSVacuum.Haar.Forest
