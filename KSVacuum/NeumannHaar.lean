import KSVacuum.NeumannStep
import KSVacuum.QuaternionHaar
import KSVacuum.HaarFrame

/-!
# Internal Haar gauges on two disjoint bands, also in moving frames
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

variable (p : I → Prop) [DecidablePred p]

variable (q : Free p → Prop) [DecidablePred q]
open Haar MeasureTheory.Measure
variable [Fintype I]

def gauges (z : I → GroupQ) : (Pins q → GroupQ) × (Pins p → GroupQ) :=
  (fun i => z i.val.val,fun j => z j.val)

theorem gauges_law : MeasurePreserving (gauges p q)
    (product probability I)
    ((product probability (Pins q)).prod (product probability (Pins p))) := by
  have s := measurePreserving_piEquivPiSubtypeProd (fun _ : I => probability) p
  have t := measurePreserving_piEquivPiSubtypeProd (fun _ : Free p => probability) q
  exact ((measurePreserving_fst.comp t).prod (MeasurePreserving.id _)).comp
    (measurePreserving_swap.comp s)

theorem gauges_left : MeasurePreserving (fun z : I → GroupQ => fun i : Pins q => z i.val.val)
    (product probability I) (product probability (Pins q)) :=
  measurePreserving_fst.comp (gauges_law p q)

omit [DecidablePred q] in
theorem gauges_right : MeasurePreserving (fun z : I → GroupQ => fun i : Pins p => z i.val)
    (product probability I) (product probability (Pins p)) :=
  measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd (fun _ : I => probability) p)

theorem gauges_framed (a b : I → GroupQ) :
    MeasurePreserving (fun z => gauges p q (reframe a b z)) (product probability I)
      ((product probability (Pins q)).prod (product probability (Pins p))) :=
  (gauges_law p q).comp (reframe_preserves probability a b)

end KSVacuum.Neumann
