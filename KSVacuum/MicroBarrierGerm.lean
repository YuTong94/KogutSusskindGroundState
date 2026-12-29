import KSVacuum.MicroBarrierSmooth

/-!
# Regularity and angular derivatives depend only on a spacetime germ
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
variable {I : Type} {s : ℝ} {Y : LinkField I} {U V : Profile I}

abbrev LocalEq (U V : Profile I) (s : ℝ) (Y : LinkField I) :=
  Function.uncurry U =ᶠ[𝓝 (s,Y)] Function.uncurry V

theorem turn_tendsto (e : I) (i : Fin 3) (X : LinkField I) :
    Tendsto (fun t => turnAt e i t X) (𝓝 0) (𝓝 X) := by
  simpa only [turnAt_zero] using (turnAt_continuous e i X).tendsto 0

variable (h : LocalEq U V s Y)
include h

theorem LocalEq.time : (fun t => U t Y) =ᶠ[𝓝 s] fun t => V t Y :=
  h.comp_tendsto (show Tendsto (fun t => (t,Y)) (𝓝 s) (𝓝 (s,Y)) from
    tendsto_id.prodMk_nhds tendsto_const_nhds)

theorem LocalEq.axis (e : I) (i : Fin 3) :
    (fun t => U s (turnAt e i t Y)) =ᶠ[𝓝 0] fun t => V s (turnAt e i t Y) :=
  h.comp_tendsto (show Tendsto (fun t => (s,turnAt e i t Y)) (𝓝 0) (𝓝 (s,Y)) from
    tendsto_const_nhds.prodMk_nhds (turn_tendsto e i Y))

theorem LocalEq.speed_eq : speed U s Y = speed V s Y := h.time.deriv_eq

theorem LocalEq.grad_eq (e : I) (i : Fin 3) : grad e i U s Y = grad e i V s Y :=
  (h.axis e i).deriv_eq

theorem LocalEq.speed : LocalEq (speed U) (speed V) s Y :=
  h.eventuallyEq_nhds.mono fun _ u => LocalEq.speed_eq u

theorem LocalEq.grad (e : I) (i : Fin 3) : LocalEq (grad e i U) (grad e i V) s Y :=
  h.eventuallyEq_nhds.mono fun _ u => LocalEq.grad_eq u e i

omit h

theorem RegularAt.congr (g : RegularAt V s Y) (h : LocalEq U V s Y) : RegularAt U s Y :=
  ⟨g.time.congr_of_eventuallyEq h.time,
    fun e i => (g.axis e i).congr_of_eventuallyEq (h.axis e i)⟩

theorem SmoothAt.congr (g : SmoothAt V s Y) (h : LocalEq U V s Y) : SmoothAt U s Y := by
  refine ⟨g.toRegularAt.congr h,?_,g.value.congr_of_eventuallyEq h,
    g.rate.congr_of_eventuallyEq h.speed,fun e i =>
      (g.first e i).congr_of_eventuallyEq (h.grad e i),
    fun e i => (g.second e i).congr_of_eventuallyEq ((h.grad e i).grad e i)⟩
  exact (g.near.and h.eventuallyEq_nhds).mono fun _ v => v.1.congr v.2

end Barrier

end KSVacuum.Physical.PW.Micro
