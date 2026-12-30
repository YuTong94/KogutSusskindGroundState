import KSVacuum.WeakTerminalInsert
import KSVacuum.WeakTerminalJacobian

/-!
# Restriction to the angular chart at each closing holonomy
-/

noncomputable section
open Finset MeasureTheory Real
open scoped Quaternion Classical
namespace KSVacuum.Weak.TerminalChart

open Haar Physical Coordinates
variable {L n : ℕ} (hl : 0 < L) (hn : 0 < n)

variable {M : ℕ} (r : Plan L M) {x J δ α b d : ℝ} (D : RestrictedAction (Bond L n) x J)

theorem sample_zero (fg : ∀ U g, act hl U g ∈ D.good ↔ U ∈ D.good)
    (U : Terminal L n) (h : ¬(U ∈ D.good ∧ U ∈ passes hl r x)) :
    sample hl r D δ α U = 0 := by
  by_cases e : U ∈ passes hl r x
  · rw [sample,Set.indicator_of_mem e,averaged_zero hl D fg U (fun p => h ⟨p,e⟩),zero_mul]
  exact Set.indicator_of_notMem e _

/-- The closing variable is arbitrary. Almost every remaining field has
a principal logarithm, and the physical tests force it into the chart. -/
theorem sample_support (fg : ∀ U g, act hl U g ∈ D.good ↔ U ∈ D.good)
    (recog : Recognized hl D b) (Ω : GroupQ) (h : Atlas.LinkBox d)
    (a : domain hl r (finRotate n) (twist Ω) b x ⊆ cube hl d) :
    ∀ᵐ v ∂ValuesLaw hl n, v ∉ restriction hl d → sample hl r D δ α (assemble hl Ω v) = 0 := by
  filter_upwards [values_ae hl (n := n)] with v p
  intro hv
  apply sample_zero hl r D fg
  intro w
  apply hv
  have q := (domain_iff hl r D b recog Ω (logarithms hl v) p).mpr (by
    simpa only [edge,rotates_log] using w)
  simpa only [rotates_log] using cube_rotates hl h (a q)

/-- Change variables after discarding the null contribution from
outside the product chart. -/
theorem integrate_rotations (h : Atlas.LinkBox d) (f : Values hl n → ℝ)
    (m : Measurable f) (p : ∀ᵐ v ∂ValuesLaw hl n, v ∉ restriction hl d → f v = 0) :
    (∫ v, f v ∂ValuesLaw hl n) =
      ∫ z in cube hl d, (localWeight hl d z).toReal * f (rotations hl z) := by
  have t := rotations_law hl (n := n) h
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero p]
  unfold ValuesLaw
  rw [← t.map_eq,integral_map t.measurable.aemeasurable m.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (weight_measurable hl d)
      (Filter.Eventually.of_forall fun z => lt_top_iff_ne_top.mpr (weight_finite hl d z))]
  rfl

theorem sample_section_meas (Ω : GroupQ) :
    Measurable (fun v => sample hl r D δ α (assemble hl Ω v)) := by
  have m : Measurable (fun v : Values hl n => (Ω,v)) :=
    measurable_const.prodMk measurable_id
  exact (sample_meas hl r D δ α).comp ((assemble_cont hl).measurable.comp m)

end KSVacuum.Weak.TerminalChart
