import KSVacuum.MicroBarrierSmooth
import KSVacuum.MicroHeatSupports

/-!
# Single-link supports from smooth spacetime functions
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier

variable {I : Type} {e : I} {F G : LinkField I → ℝ}

theorem plug_fixed (e : I) (X : LinkField I) : Continuous (plug e X) :=
  (plug_continuous e).comp (show Continuous (fun q : GroupQ => (X,q)) from
    continuous_const.prodMk continuous_id)

theorem turnAt_plug (e : I) (i : Fin 3) (t : ℝ) (X : LinkField I) (q : GroupQ) :
    turnAt e i t (plug e X q) = plug e X (turn i t q) := by
  change plug e (plug e X q) (turn i t (plug e X q e)) = _
  rw [plug_self,plug_twice]

theorem angular_plug (e : I) (i : Fin 3) (X : LinkField I) (F : LinkField I → ℝ) :
    angularD i (F ∘ plug e X) = diff e i F ∘ plug e X := by
  funext q
  simp only [angularD,Function.comp_apply,diff,turnAt_plug]

theorem angular_of_turn (i : Fin 3) (h : Continuous F) (k : Continuous G)
    (d : ∀ Y, HasDerivAt (fun t => F (turnAt e i t Y)) (G Y) 0) (X : LinkField I) :
    HasAngular i (F ∘ plug e X) (G ∘ plug e X) := by
  refine ⟨h.comp (plug_fixed e X),k.comp (plug_fixed e X),fun q t => ?_⟩
  have w := d (plug e X (turn i t q))
  have u := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact w :
    HasDerivAt (fun z => F (turnAt e i z (plug e X (turn i t q))))
      (G (plug e X (turn i t q))) (t-t))
  simpa only [turnAt_plug,turn_add,sub_add_cancel,Function.comp_def] using u

variable [Fintype I] {U : Profile I} {s l c : ℝ} (h : Smooth l c Set.univ U)
include h

theorem Smooth.link (hs : s ∈ Set.Icc l c) (e : I) (X : LinkField I) :
    LinkSmooth (U s ∘ plug e X) := by
  have d (i : Fin 3) : Joint l c (grad e i U) :=
    joint_of_global (fun t ht Y => (h t ht Y trivial).first e i)
  have r (i : Fin 3) : Joint l c (grad e i (grad e i U)) :=
    joint_of_global (fun t ht Y => (h t ht Y trivial).second e i)
  constructor
  · intro i
    rw [angular_plug]
    exact angular_of_turn i (h.joint.at_time hs) ((d i).at_time hs)
      (fun Y => (h s hs Y trivial).toRegularAt.along e i) X
  intro i
  rw [angular_plug,angular_plug]
  exact angular_of_turn i ((d i).at_time hs) ((r i).at_time hs)
    (fun Y => (h s hs Y trivial).toRegularAt.twice e i) X

theorem Smooth.lap (e : I) : Joint l c (fun t => lapAt e (U t)) := by
  have r (i : Fin 3) : Joint l c (grad e i (grad e i U)) :=
    joint_of_global (fun t ht Y => (h t ht Y trivial).second e i)
  change Continuous (fun x : Set.Icc l c × LinkField I => lapAt e (U x.1) x.2)
  simp only [lapAt_diff]
  exact continuous_finsetSum _ fun i _ => r i

end Barrier

end KSVacuum.Physical.PW.Micro
