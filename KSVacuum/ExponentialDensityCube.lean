import KSVacuum.ExponentialDensityDeterminant
import KSVacuum.HopfCube

/-!
# Volume on the parameter cube and the exact Hopf samples
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory
open scoped RealInnerProductSpace ContDiff Quaternion Classical
namespace KSVacuum.Atlas.ExponentialDensity

open Set Quadrature.Hopf
open scoped Haar
open scoped unitInterval

abbrev Parameters := Fin 3 → I

def cube := (univ : Set (Fin 3)).pi (fun _ => I)

def project (p : Parameters) : Color := fun i => p i

def box (p : Parameters) : Box := (p 0,p 1,p 2)
def sample (p : Parameters) := coords (box p)

theorem project_cont : Continuous project :=
  continuous_pi fun i => continuous_subtypeVal.comp (continuous_apply i)

theorem project_law :
    MeasurePreserving project volume ((volume : Measure Color).restrict cube) := by
  rw [volume_pi,cube,volume_pi,Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ (f := fun _ => Subtype.val) fun _ =>
    unitInterval.measurePreserving_subtypeVal

theorem box_law : MeasurePreserving box volume volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (2+1) => I) 0)
  exact ((MeasurePreserving.id (volume : Measure I)).prod
    (volume_preserving_piFinTwo (fun _ => I))).comp h

theorem sample_law : MeasurePreserving sample volume linkHaar := cube_law.comp box_law

theorem sample_cont : Continuous sample := by
  unfold sample box
  fun_prop

def center : Color := fun _ => 1/2

theorem center_open : cube ∈ 𝓝 center :=
  mem_of_superset ((isOpen_set_pi finite_univ (fun _ : Fin 3 => fun _ => isOpen_Ioo (a := (0:ℝ)) (b := 1))).mem_nhds
    (show center ∈ (univ : Set (Fin 3)).pi (fun _ => Ioo (0:ℝ) 1) from
      fun _ _ => by norm_num [center])) (fun _ hx i hi => Ioo_subset_Icc_self (hx i hi))

end KSVacuum.Atlas.ExponentialDensity
