import KSVacuum.TreeSlots
import KSVacuum.HaarClosure

/-!
# The exact spatial Haar law

Split a product of link Haar probabilities at the tree. The frame
from the integrated tree links acts by left and right translations
on each of the other coordinates. The residual link law has total
mass one, including when there are several time slices.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace KSVacuum.Haar
variable {N : ℕ} {G : Type*} [Group G]

def frame (hn : 0 < N) (u : Branch N → G) (v : Sites N) :=
  transport (fun i => u (bottom hn i)) v.1 *
    transport (fun i => u (vertical v.1 i)) v.2

def target (hn : 0 < N) (e : Edge N) : Sites N :=
  let w := move (liftSite e.1) e.2 1
  (residue hn w.1,residue hn w.2)

def sourceFrame (hn : 0 < N) (u : Branch N → G) (i : Free N) :=
  frame hn u i.val.1

def targetFrame (hn : 0 < N) (u : Branch N → G) (i : Free N) :=
  frame hn u (target hn i.val)

def fix (hn : 0 < N) (U : Edge N → G) : Free N → G :=
  let f := frame hn (fun i => U i.val)
  fun i => f i.val.1 * U i.val * (f (target hn i.val))⁻¹

variable [MeasurableSpace G] [MeasurableMul₂ G]

theorem frame_measurable (hn : 0 < N) (v : Sites N) :
    Measurable (fun u : Branch N → G => frame hn u v) := by
  have e (b : Fin (N-1) → Branch N) (j : ℕ) :
      Measurable (fun u : Branch N → G => transport (fun i => u (b i)) j) :=
    (transport_measurable _ _).comp
      (Measurable.of_eval (fun i => measurable_pi_apply (b i)))
  exact (e (bottom hn) _).mul (e (vertical v.1) _)

variable [MeasurableInv G] (ν : Measure G) [IsProbabilityMeasure ν]
  [IsMulLeftInvariant ν] [IsMulRightInvariant ν]

theorem split (hn : 0 < N) :
    MeasurePreserving (fun U : Edge N → G => ((fun i : Branch N => U i.val),fix hn U))
      (product ν (Edge N)) ((product ν (Branch N)).prod (product ν (Free N))) := by
  have hg : Measurable (sourceFrame (G := G) hn) :=
    Measurable.of_eval (fun i => frame_measurable hn i.val.1)
  have hh : Measurable (targetFrame (G := G) hn) :=
    Measurable.of_eval (fun i => frame_measurable hn (target hn i.val))
  exact (dependent_frames ν hg hh).comp
    (measurePreserving_piEquivPiSubtypeProd (fun _ : Edge N => ν) onTree)

theorem residual_law (hn : 0 < N) :
    MeasurePreserving (fix hn) (product ν (Edge N)) (product ν (Free N)) :=
  measurePreserving_snd.comp (split ν hn)

theorem time_slices (hn : 0 < N) (n : ℕ) :
    MeasurePreserving (fun U : Fin n → Edge N → G => fun j => fix hn (U j))
      (Measure.pi fun _ : Fin n => product ν (Edge N))
      (Measure.pi fun _ : Fin n => product ν (Free N)) :=
  measurePreserving_pi _ _ (fun _ => residual_law ν hn)

end KSVacuum.Haar
