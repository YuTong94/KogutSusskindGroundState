import KSVacuum.MicroTransportRotation
import KSVacuum.MicroTransportReal
import KSVacuum.MicroTransportMomentum

/-!
# Closure of real transport sources under the angular differential operators
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset
open Haar

variable {X Y : State N M} {s r : ℝ}
variable {x : Input N M} {f g : Source N M}

theorem RealSource.const (r a : ℝ) : RealSource r (fun _ : Input N M => (a:ℂ)) :=
  by
    intro _ _ _ _
    exact ⟨contDiffAt_const,Complex.ofReal_im a⟩

theorem RealSource.add (a : RealSource r f) (b : RealSource r g) :
    RealSource r (fun x => f x + g x) := by
  intro s X Y h
  refine ⟨(a h).1.add (b h).1,?_⟩
  rw [Complex.add_im,(a h).2,(b h).2,add_zero]

theorem RealSource.sub (a : RealSource r f) (b : RealSource r g) :
    RealSource r (fun x => f x - g x) := by
  intro s X Y h
  refine ⟨(a h).1.sub (b h).1,?_⟩
  rw [Complex.sub_im,(a h).2,(b h).2,sub_zero]

theorem RealSource.mul (a : RealSource r f) (b : RealSource r g) :
    RealSource r (fun x => f x * g x) := by
  intro s X Y h
  refine ⟨(a h).1.mul (b h).1,?_⟩
  rw [Complex.mul_im,(a h).2,(b h).2,mul_zero,zero_mul,add_zero]

theorem RealSource.half (a : RealSource r f) : RealSource r (fun x => f x / 2) := by
  intro s X Y h
  refine ⟨(a h).1.div_const _,?_⟩
  simp [(a h).2]

theorem RealSource.sum {J : Type} {u : J → Source N M} {S : Finset J}
    (a : ∀ j ∈ S, RealSource r (u j)) :
    RealSource r (fun x => ∑ j ∈ S, u j x) := by
  intro s X Y h
  refine ⟨ContDiffAt.sum (fun j b => (a j b h).1),?_⟩
  rw [Complex.im_sum]
  exact sum_eq_zero fun j b => (a j b h).2

theorem RealSource.lap (a : RealSource r f) : RealSource r (lapC f) :=
  RealSource.sum fun e _ => RealSource.sum fun i _ => (a.angular e i).angular e i

theorem RealSource.pair (a : RealSource r f) (b : RealSource r g) :
    RealSource r (pairC f g) :=
  RealSource.sum fun e _ => RealSource.sum fun i _ => (a.angular e i).mul (b.angular e i)

end KSVacuum.Physical.MicroEuler
