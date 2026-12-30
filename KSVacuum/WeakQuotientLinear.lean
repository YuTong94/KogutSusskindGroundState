import KSVacuum.WeakQuotientActual
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Real linearity of the twisted free-slot extension
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Torus

open Haar Haar.Forest Physical.PW.Micro KSVacuum.QuotientVolume.Interval
open Fin.CommRing
variable {N M S d : ℕ} [NeZero N] [NeZero M] [NeZero S] [NeZero d]
    {P : Rect.Mesh d N N (S*d) M M S}

namespace Aligned
open KSVacuum.QuotientVolume.Star
open Rect.TreeChart.Twisted
variable (h : Aligned P) (Ω : GroupQ) {K : Type} [Fintype K] (label : K ≃ FreeSlots P)

variable (clock : ∀ i : ℤ, P.time.axis.t i = i*d)

def freeAddHom : (K → ℝ) →+ Circle.Data N (S*d) where
  toFun := (h.physical Ω label).U d (NeZero.pos d)
  map_add' := (h.actual Ω label clock).U_add (h.free_add Ω label)
  map_zero' := by
    have t := (h.actual Ω label clock).U_add (h.free_add Ω label) 0 0
    rw [add_zero] at t
    exact left_eq_add.mp t

def freeLinear : (K → ℝ) →L[ℝ] Circle.Data N (S*d) :=
  let f := h.freeAddHom Ω label clock
  f.toRealLinearMap (Measure.AddMonoidHom.continuous_of_measurable f (by
    let b := h.physical Ω label
    change Measurable (fun u : K → ℝ => (b.block d (NeZero.pos d)).symm (0,0,u))
    exact (b.block d (NeZero.pos d)).symm.measurable.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))))

theorem freeLinear_apply (u : K → ℝ) :
    h.freeLinear Ω label clock u = (h.physical Ω label).U d (NeZero.pos d) u := rfl

include clock in
theorem U_smul (r : ℝ) (u : K → ℝ) :
    (h.physical Ω label).U d (NeZero.pos d) (r • u) =
      r • (h.physical Ω label).U d (NeZero.pos d) u := by
  rw [← h.freeLinear_apply Ω label clock,← h.freeLinear_apply Ω label clock,map_smul]

end Aligned

end KSVacuum.QuotientVolume.Torus
