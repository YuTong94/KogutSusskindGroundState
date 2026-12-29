import KSVacuum.WeakTerminalFields
import KSVacuum.ResidualVolume
import KSVacuum.ArrayChartProduct
import KSVacuum.ExponentialDensityNormalized
import KSVacuum.VolumeError

/-!
# Product Haar measure for the terminal exponential chart
-/

noncomputable section
open Finset MeasureTheory Real
open scoped Quaternion Classical
namespace KSVacuum.Weak.TerminalChart

open Haar Physical Coordinates
variable {L n : ℕ} (hl : 0 < L) (hn : 0 < n)

open Atlas Atlas.ArrayChart
open scoped ENNReal

def cube (d : ℝ) := triples hl (n := n) ⁻¹' coords d (Labels hl n)
def localWeight (d : ℝ) (z : Space hl (Fin n)) := weight d (triples hl z)
def restriction (d : ℝ) := region d (1 : Values hl n)

theorem triples_law : MeasurePreserving (triples hl (n := n)) volume volume := by
  let e := Equiv.prodAssoc (Fin n) (Slot hl) (Fin 3)
  let m := MeasurableEquiv.piCongrLeft (fun _ : Fin n × Slot hl × Fin 3 => ℝ) e
  have p := (volume_measurePreserving_piCongrLeft (fun _ : Fin n × Slot hl × Fin 3 => ℝ) e).symm m
  exact ((separate_preserves (Labels hl n)).symm (separate (Labels hl n))).comp
    (p.comp (PiLp.volume_preserving_ofLp (Fin n × Slot hl × Fin 3)))

theorem cube_meas (d : ℝ) : MeasurableSet (cube hl (n := n) d) :=
  (triples_law hl).measurable (coords_open d _).measurableSet

theorem weight_measurable (d : ℝ) : Measurable (localWeight hl (n := n) d) :=
  weight_meas.comp (triples_law hl).measurable

theorem triples_weight (d : ℝ) :
    MeasurePreserving (triples hl (n := n))
      ((volume.restrict (cube hl d)).withDensity (localWeight hl d))
      ((volume.restrict (coords d (Labels hl n))).withDensity (weight d)) := by
  have p := (triples_law hl (n := n)).restrict_preimage (coords_open d _).measurableSet
  refine ⟨p.measurable,?_⟩
  unfold cube localWeight
  rw [Initialization.density_map _ p.measurable weight_meas,p.map_eq]

theorem rotations_law {d : ℝ} (h : LinkBox d) :
    MeasurePreserving (rotations hl (n := n))
      ((volume.restrict (cube hl d)).withDensity (localWeight hl d))
      ((product probability (Labels hl n)).restrict (restriction hl d)) := by
  have a := (product_law h (1 : Values hl n)).comp (triples_weight hl d)
  have e : put (1 : Values hl n) ∘ triples hl = rotations hl := by
    funext z i
    simp [put,rotations]
  rwa [e] at a

end KSVacuum.Weak.TerminalChart
