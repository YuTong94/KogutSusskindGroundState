import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.Linarith

/-!
# Continuous fields and partial derivatives for the rectangular Neumann problem
-/

noncomputable section
open Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

abbrev Fn (I : Type) := C(I → ℝ, ℝ)

def coord (i : I) : Fn I := ⟨fun x => x i, continuous_apply _⟩
def boltz (U : Fn I) : Fn I := ⟨fun x => exp (-U x), U.continuous.neg.rexp⟩

@[simp] theorem coord_apply (i : I) (x : I → ℝ) : coord i x = x i := rfl
@[simp] theorem boltz_apply (U : Fn I) (x : I → ℝ) : boltz U x = exp (-U x) := rfl

variable [DecidableEq I]

def Slope (i : I) (f g : Fn I) : Prop :=
  ∀ (x : I → ℝ) (t : ℝ), HasDerivAt (fun s => f (Function.update x i s))
    (g (Function.update x i t)) t

namespace Slope
variable {i : I} {f f' g g' : Fn I}

theorem at_point (h : Slope i f f') (x : I → ℝ) :
    HasDerivAt (fun s => f (Function.update x i s)) (f' x) (x i) := by
  simpa using h x (x i)

theorem zero (i : I) : Slope i 0 0 := fun _ t => hasDerivAt_const t (0 : ℝ)

theorem one (i : I) : Slope i 1 0 := fun _ t => hasDerivAt_const t (1 : ℝ)

theorem coordinate (i : I) : Slope i (coord i) 1 := by
  intro x t
  simpa using hasDerivAt_id' t

theorem add (h : Slope i f f') (k : Slope i g g') : Slope i (f+g) (f'+g') :=
  fun x t => (h x t).add (k x t)

theorem sub (h : Slope i f f') (k : Slope i g g') : Slope i (f-g) (f'-g') :=
  fun x t => (h x t).sub (k x t)

theorem neg (h : Slope i f f') : Slope i (-f) (-f') := fun x t => (h x t).neg

theorem smul (h : Slope i f f') (a : ℝ) : Slope i (a • f) (a • f') :=
  fun x t => (h x t).const_mul a

theorem mul (h : Slope i f f') (k : Slope i g g') :
    Slope i (f*g) (f'*g + f*g') := fun x t => (h x t).fun_mul (k x t)

theorem weight (h : Slope i f f') : Slope i (boltz f) (boltz f * (-f')) :=
  fun x t => (h x t).neg.exp

theorem independent (h : ∀ x t, f (Function.update x i t) = f x) : Slope i f 0 := by
  intro x t
  simp only [h]
  exact hasDerivAt_const t (f x)

end Slope

structure Box (I : Type) where
  lo : I → ℝ
  hi : I → ℝ
  lt : ∀ i, lo i < hi i

namespace Box
variable (B : Box I)
def carrier := Icc B.lo B.hi
def face (i : I) (x : I → ℝ) := x i = B.lo i ∨ x i = B.hi i
def Vanish (i : I) (f : Fn I) : Prop := ∀ x, B.face i x → f x = 0
end Box

end KSVacuum.Neumann
