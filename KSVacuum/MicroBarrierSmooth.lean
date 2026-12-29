import KSVacuum.MicroBarrierTransport
import KSVacuum.MicroBarrierTime
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Local regularity for the deterministic comparison principle
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
open scoped ContDiff
variable {I : Type}

def grad (e : I) (i : Fin 3) (U : Profile I) : Profile I := fun s => diff e i (U s)

structure RegularAt (U : Profile I) (s : ℝ) (Y : LinkField I) : Prop where
  time : DifferentiableAt ℝ (fun t => U t Y) s
  axis : ∀ e i, ContDiffAt ℝ 2 (fun t => U s (turnAt e i t Y)) 0

structure SmoothAt (U : Profile I) (s : ℝ) (Y : LinkField I) : Prop extends RegularAt U s Y where
  near : ∀ᶠ z in 𝓝 (s,Y), RegularAt U z.1 z.2
  value : ContinuousAt (Function.uncurry U) (s,Y)
  rate : ContinuousAt (Function.uncurry (speed U)) (s,Y)
  first : ∀ e i, ContinuousAt (Function.uncurry (grad e i U)) (s,Y)
  second : ∀ e i, ContinuousAt (Function.uncurry (grad e i (grad e i U))) (s,Y)

def Smooth (l c : ℝ) (D : Set (LinkField I)) (U : Profile I) :=
  ∀ s ∈ Set.Icc l c, ∀ Y ∈ D, SmoothAt U s Y

variable {s l c : ℝ} {Y : LinkField I} {U : Profile I}

theorem turnAt_continuous (e : I) (i : Fin 3) (X : LinkField I) :
    Continuous (fun t => turnAt e i t X) := by
  apply continuous_pi
  intro j
  by_cases h : j = e
  · subst j
    simp only [turnAt_self]
    have d : Continuous (fun t : ℝ => rotor i (t/2)) :=
      (rotor_cont i).comp (continuous_id.div_const 2)
    exact d.mul (continuous_const (y := X e))
  simp only [turnAt_other h]
  exact continuous_const

theorem RegularAt.along (h : RegularAt U s Y) (e : I) (i : Fin 3) :
    HasDerivAt (fun t => U s (turnAt e i t Y)) (grad e i U s Y) 0 :=
  ((h.axis e i).differentiableAt (by norm_num)).hasDerivAt

theorem RegularAt.twice (h : RegularAt U s Y) (e : I) (i : Fin 3) :
    HasDerivAt (fun t => grad e i U s (turnAt e i t Y)) (grad e i (grad e i U) s Y) 0 := by
  suffices v : DifferentiableAt ℝ (fun t => grad e i U s (turnAt e i t Y)) 0 from v.hasDerivAt
  simp only [grad,diff_turnAt]
  exact ((h.axis e i).derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero

variable [Fintype I]

theorem joint_of_global (h : ∀ s ∈ Set.Icc l c, ∀ Y, ContinuousAt (Function.uncurry U) (s,Y)) :
    Joint l c U := by
  rw [Joint,continuous_iff_continuousAt]
  intro x
  have d : Continuous (fun p : Set.Icc l c × LinkField I => ((p.1:ℝ),p.2)) :=
    (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd
  exact ContinuousAt.comp (f := fun p : Set.Icc l c × LinkField I => ((p.1:ℝ),p.2))
    (x := x) (h x.1 x.1.property x.2) d.continuousAt

theorem Smooth.joint (h : Smooth l c Set.univ U) : Joint l c U :=
  joint_of_global fun s hs Y => (h s hs Y trivial).value

theorem Smooth.rate (h : Smooth l c Set.univ U) : Joint l c (speed U) :=
  joint_of_global fun s hs Y => (h s hs Y trivial).rate

end Barrier

end KSVacuum.Physical.PW.Micro
