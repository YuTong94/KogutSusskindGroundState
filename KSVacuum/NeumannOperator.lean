import KSVacuum.NeumannSplit
import Mathlib.Tactic.Ring

/-!
# The weighted Neumann operator on a class of smooth tests

Only the gradient, second derivatives and two kinds of third derivatives
of a test are needed. They are carried as fields with derivative
certificates. No solvability assumption is part of the definition.
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type} [DecidableEq I]

structure Potential (I : Type) [DecidableEq I] where
  U : Fn I
  A : I → Fn I
  H : I → I → Fn I
  dU : ∀ i, Slope i U (A i)
  dA : ∀ i j, Slope i (A j) (H i j)

def Potential.scaled (P : Potential I) (t : ℝ) : Potential I where
  U := t • P.U
  A i := t • P.A i
  H i j := t • P.H i j
  dU i := (P.dU i).smul t
  dA i j := (P.dA i j).smul t

structure Test (B : Box I) where
  g : I → Fn I
  h : I → I → Fn I
  k : I → I → Fn I
  dg : ∀ i j, Slope i (g j) (h i j)
  symm : ∀ i j, h i j = h j i
  dh : ∀ i j, Slope i (h j j) (k i j)
  mixed : ∀ i j, Slope j (h i j) (k i j)
  normal : ∀ i, B.Vanish i (g i)
  cross : ∀ i j, i ≠ j → B.Vanish j (h i j)

namespace Test
variable {B : Box I} (v u : Test B) (P : Potential I)

def zero (B : Box I) : Test B where
  g _ := 0
  h _ _ := 0
  k _ _ := 0
  dg i _ := Slope.zero i
  symm _ _ := rfl
  dh i _ := Slope.zero i
  mixed _ j := Slope.zero j
  normal _ _ _ := rfl
  cross _ _ _ _ _ := rfl

def plus : Test B where
  g i := v.g i + u.g i
  h i j := v.h i j + u.h i j
  k i j := v.k i j + u.k i j
  dg i j := (v.dg i j).add (u.dg i j)
  symm i j := by rw [v.symm i j, u.symm i j]
  dh i j := (v.dh i j).add (u.dh i j)
  mixed i j := (v.mixed i j).add (u.mixed i j)
  normal i x hx := by simp [v.normal i x hx, u.normal i x hx]
  cross i j e x hx := by simp [v.cross i j e x hx, u.cross i j e x hx]

def scale (a : ℝ) : Test B where
  g i := a • v.g i
  h i j := a • v.h i j
  k i j := a • v.k i j
  dg i j := (v.dg i j).smul _
  symm i j := by rw [v.symm i j]
  dh i j := (v.dh i j).smul _
  mixed i j := (v.mixed i j).smul _
  normal i x hx := by simp [v.normal i x hx]
  cross i j e x hx := by simp [v.cross i j e x hx]

def R (i : I) : Fn I := P.A i * v.g i - v.h i i

variable [Fintype I]

def D : Fn I := ∑ i, v.R P i
def DW (w : I → ℝ) : Fn I := ∑ i, w i ^ 2 • v.R P i

theorem D_plus : (v.plus u).D P = v.D P + u.D P := by
  simp only [D, R, plus, mul_add, add_sub_add_comm, sum_add_distrib]

theorem D_scale (a : ℝ) : (v.scale a).D P = a • v.D P := by
  simp only [D, R, scale, mul_smul_comm, ← smul_sub, Finset.smul_sum]

theorem D_zero : (zero B).D P = 0 := by simp [D, R, zero]

theorem DW_one : v.DW P (fun _ => 1) = v.D P := by simp [DW, D]

end Test

end KSVacuum.Neumann
