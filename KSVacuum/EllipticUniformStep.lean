import KSVacuum.EllipticBlockComposition

/-!
# Uniform outer axis at its actual pitch and transport of its kernel
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

variable {p q m n r k : ℕ} {g : AxisMap k} {u : AxisMap r} {a : AxisMap p}

def changePitch (w : p = q) (a : AxisMap p) : AxisMap q := w ▸ a

theorem change_regular {l : ℕ} [NeZero l] [NeZero m] (w : p = q) (h : a.Regular m l) :
    (changePitch w a).Regular m l := by subst q; exact h

theorem change_cascade (w : p = q) (h : Cascade g u a) :
    Cascade g u (changePitch w a) := by subst q; exact h

theorem change_knot (w : p = q) (a : AxisMap p) (j : ℤ) :
    (changePitch w a).t j = a.t j := by subst q; rfl

def uniformStep (hp : 100 ≤ p) : AxisMap p := changePitch (one_mul p) (uniformAxis hp)

theorem step_regular (hp : 100 ≤ p) (m : ℕ) [NeZero m] [NeZero (p*m)] :
    (uniformStep hp).Regular m (p*m) :=
  change_regular _ (uniform_regular hp m)

theorem step_knot (hp : 100 ≤ p) (j : ℤ) :
    (uniformStep hp).t j = p*j := by rw [uniformStep,change_knot,uniform_knot]

theorem step_cascade (hp : 100 ≤ p) (hq : 0 < q) (hpq : 0 < p*q) (s : Pattern n) :
    Cascade (s.axis hpq) (s.axis hq) (uniformStep hp) :=
  change_cascade _ (Cascade.word hp hq hpq s)

end KSVacuum.Uneven.Slab.Elliptic
