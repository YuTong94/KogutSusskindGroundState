import KSVacuum.WeakMaxwellAdd
import KSVacuum.RootedJetReadSlot

/-!
# The physical twisted readout is a measurable real linear map
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.TreeChart.Twisted

open QuotientVolume

variable {N M T S d : ℕ} [NeZero N] [NeZero M] [NeZero T] [NeZero S]
    (P : Mesh d N N T M M S) (g : GroupQ)

theorem readCircle_scalar (r : ℝ) (x : Circle.Data N T) :
    readCircle P g (r • x) = r • readCircle P g x := by
  have t : fromCircle (r • x) = r • fromCircle x := by
    funext i
    exact map_smul Atlas.embed r
      (fun c => x ((circleLabel N T i).1,(circleLabel N T i).2,c))
  have u : unfoldField g (r • fromCircle x) = r • unfoldField g (fromCircle x) := by
    funext i
    simp only [unfoldField,periodize,Pi.smul_apply,map_smul]
  funext s
  simp only [readCircle,t,read,u,toCircle,restrictField,← coverMap_apply,map_smul,
    colour_smul,Pi.smul_apply,smul_eq_mul]

def readLinear : Circle.Data N T →ₗ[ℝ] Circle.Data M S where
  toFun := readCircle P g
  map_add' := readCircle_add P g
  map_smul' := readCircle_scalar P g

theorem readCircle_meas : Measurable (readCircle P g) :=
  (readLinear P g).continuous_of_finiteDimensional.measurable

end KSVacuum.Haar.Forest.Rect.TreeChart.Twisted
