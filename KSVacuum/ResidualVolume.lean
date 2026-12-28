import KSVacuum.CentralBoxes

/-!
# Reassembling the scalar and three-coordinate measures

The reindexing proof adapts KSRefinement.ColorVolume. See docs/Sources.md.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal KSVacuum.Haar InnerProductSpace
namespace KSVacuum.Atlas
open Initialization Initialization.Cells Haar
set_option maxRecDepth 6000

variable {S N : ℕ} (hn : 0 < N) (hS : 2 ≤ S) (hN : N ≤ S)

open Physical.Tensor
variable {d : ℝ}

def separate (I : Type) : (I → Color) ≃ᵐ (I × Fin 3 → ℝ) where
  toFun := Function.uncurry
  invFun := Function.curry
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply i.2).comp (measurable_pi_apply i.1)
  measurable_invFun := measurable_pi_iff.mpr fun i =>
    measurable_pi_iff.mpr fun j => measurable_pi_apply (i,j)

theorem separate_preserves (I : Type) [Fintype I] : MeasurePreserving (separate I) := by
  refine ⟨(separate I).measurable,?_⟩
  rw [volume_pi (ι := I × Fin 3)]
  refine (Measure.pi_eq fun s hs => ?_).symm
  have he : separate I ⁻¹' univ.pi s =
      univ.pi (fun i : I => univ.pi (fun j => s (i,j))) := by
    ext x
    simp [Set.mem_pi,separate]
    rfl
  rw [Measure.map_apply (separate I).measurable (MeasurableSet.univ_pi hs),
    he,volume_pi,Measure.pi_pi,Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ => by rw [volume_pi,Measure.pi_pi]

def group (x : Residual N) (i : Free N) : Color := fun j => x (i,j)

def domain (d : ℝ) (N : ℕ) : Set (Residual N) :=
  group ⁻¹' univ.pi (fun _ => ball (0 : Color) d)

theorem grouping (N : ℕ) : MeasurePreserving (group (N := N)) :=
  (MeasurePreserving.symm _ (separate_preserves (Free N))).comp
    (PiLp.volume_preserving_ofLp (Label N))

theorem domain_meas (d : ℝ) (N : ℕ) : MeasurableSet (domain d N) :=
  (grouping N).measurable (MeasurableSet.univ_pi fun _ => measurableSet_ball)

theorem domain_iff {x : Residual N} : x ∈ domain d N ↔ ∀ i, ‖group x i‖ < d := by
  simp [domain]

include hS in
theorem region_sub (hd : reach S < d) (p : Clean N S) : region p ⊆ domain d N := by
  intro x hx
  exact domain_iff.mpr fun i => (cell_radius hS (hx i)).trans_lt hd

def densityArray (d : ℝ) (w : Free N → Color) :=
  ∏ i, ENNReal.ofReal (haarJac d (w i))

def residualJac (d : ℝ) (x : Residual N) := densityArray d (group x)

theorem densityArray_meas : Measurable (densityArray (N := N) d) :=
  Finset.measurable_prod _ fun i _ => ((haarJac_smooth d 0).continuous.measurable.comp
    (measurable_pi_apply i)).ennreal_ofReal

theorem residualJac_meas : Measurable (residualJac (N := N) d) :=
  densityArray_meas.comp (grouping N).measurable

theorem residualJac_ne (x : Residual N) : residualJac d x ≠ ∞ :=
  ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

theorem LinkBox.group_law (h : LinkBox d) (N : ℕ) : MeasurePreserving group
    ((volume.restrict (domain d N)).withDensity (residualJac d))
    (Measure.pi (fun _ : Free N => linkMeasure d)) := by
  have : IsFiniteMeasure (linkMeasure d) := by
    rw [← Measure.isFiniteMeasure_map_iff h.haar.measurable.aemeasurable,h.haar.map_eq]
    infer_instance
  have t := (grouping N).restrict_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_ball (x := (0:Color)) (ε := d))
  refine ⟨t.measurable,?_⟩
  unfold residualJac domain
  rw [density_map _ t.measurable densityArray_meas,t.map_eq,volume_pi,
    Measure.restrict_pi_pi]
  have : ∀ _ : Free N, SigmaFinite ((volume.restrict (ball (0 : Color) d)).withDensity
      fun x => ENNReal.ofReal (haarJac d x)) := fun _ => inferInstanceAs (SigmaFinite (linkMeasure d))
  exact ProductLaw.piDensity (fun _ : Free N => volume.restrict (ball (0 : Color) d))
    (fun _ x => ENNReal.ofReal (haarJac d x))
    (fun _ => (haarJac_smooth d 0).continuous.measurable.ennreal_ofReal)

end KSVacuum.Atlas
