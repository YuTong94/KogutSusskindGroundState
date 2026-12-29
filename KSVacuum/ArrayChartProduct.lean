import KSVacuum.HaarLinkChart
import KSVacuum.YMProductDensity

/-!
# Haar measure in right-translated product charts for arbitrary finite sets
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Topology Set Metric
open scoped ContDiff ENNReal Classical
namespace KSVacuum.Atlas.ArrayChart

open Haar
variable {I : Type} [Fintype I] {d : ℝ} (h : LinkBox d)
  (g u : I → SU2) (x y : I → Color)

def coords (d : ℝ) (I : Type) := (univ : Set I).pi fun _ => ball (0 : Color) d
def region (d : ℝ) (g : I → SU2) := univ.pi fun i => linkPatch d (g i)
def put (i : I) := rotate (x i) * g i
def read (i : I) := angle (u i * (g i)⁻¹)
def jac (d : ℝ) (x : I → Color) := ∏ i, haarJac d (x i)
def weight (d : ℝ) (x : I → Color) := ∏ i, ENNReal.ofReal (haarJac d (x i))

theorem coords_open (d : ℝ) (I : Type) [Fintype I] : IsOpen (coords d I) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_ball

theorem region_open (d : ℝ) : IsOpen (region d g) :=
  isOpen_set_pi finite_univ fun _ _ => linkPatch_open _ _

theorem weight_meas : Measurable (weight d (I := I)) :=
  Finset.measurable_prod _ fun i _ => ((haarJac_smooth d 0).continuous.measurable.comp
    (measurable_pi_apply i)).ennreal_ofReal

include h

theorem product_law :
    MeasurePreserving (put g) ((volume.restrict (coords d I)).withDensity (weight d))
      ((Haar.product linkHaar I).restrict (region d g)) := by
  have : IsFiniteMeasure (linkMeasure d) := h.finite
  have b : ∀ _ : I, SigmaFinite ((volume.restrict (ball (0 : Color) d)).withDensity
      fun x => ENNReal.ofReal (haarJac d x)) := fun _ => inferInstanceAs (SigmaFinite (linkMeasure d))
  rw [Haar.product,region,Measure.restrict_pi_pi,coords,volume_pi,Measure.restrict_pi_pi]
  unfold weight
  rw [ProductLaw.piDensity _ _ (fun _ => (haarJac_smooth d 0).continuous.measurable.ennreal_ofReal)]
  exact measurePreserving_pi _ _ (f := fun i x => rotate x * g i) (fun i => h.translated (g i))

end KSVacuum.Atlas.ArrayChart
