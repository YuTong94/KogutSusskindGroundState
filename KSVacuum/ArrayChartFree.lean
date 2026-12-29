import KSVacuum.ArrayChartSlices

/-!
# The free-link coordinates relative to parent-dependent references
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Topology Set Metric
open scoped ContDiff ENNReal Classical
namespace KSVacuum.Atlas.ArrayChart

open Haar
variable {I : Type} [Fintype I] {d : ℝ} (h : LinkBox d)
  (g u : I → SU2) (x y : I → Color)
variable {A : Type} [MeasurableSpace A] (Z : A → I → SU2)
  {D : Set (A × (I → Color))}

def expand (v : A × (I → Color)) := (v.1,put (Z v.1) v.2)
def extract (v : A × (I → SU2)) := (v.1,read (Z v.1) v.2)

omit [Fintype I] in
theorem expand_meas (h : Measurable Z) : Measurable (expand Z) :=
  measurable_fst.prodMk (Measurable.of_eval fun i =>
    (continuous_rotate.measurable.comp ((measurable_pi_apply i).comp measurable_snd)).mul
      ((measurable_pi_apply i).comp (h.comp measurable_fst)))

omit [Fintype I] in
theorem extract_meas (h : Measurable Z) : Measurable (extract Z) :=
  measurable_fst.prodMk (Measurable.of_eval fun i => continuous_angle.measurable.comp
    (((measurable_pi_apply i).comp measurable_snd).mul
      ((measurable_pi_apply i).comp (h.comp measurable_fst)).inv))

omit [Fintype I] [MeasurableSpace A] in
theorem expand_slice (a : A) : along (expand Z '' D) a = put (Z a) '' along D a := by
  ext u
  change (a,u) ∈ expand Z '' D ↔ _
  constructor
  · rintro ⟨⟨b,y⟩,hy,e⟩
    change (b,put (Z b) y) = (a,u) at e
    rw [Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl⟩
    exact ⟨y,hy,rfl⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨(a,y),hy,rfl⟩

include h

omit [Fintype I] [MeasurableSpace A] in
theorem expand_left (p : ∀ z ∈ D, z.2 ∈ coords d I) : LeftInvOn (extract Z) (expand Z) D := by
  intro z hz
  rw [expand,extract,read_put h _ _ (p z hz)]

omit [Fintype I] [MeasurableSpace A] in
theorem expand_set (p : ∀ z ∈ D, z.2 ∈ coords d I) :
    expand Z '' D = (extract Z ⁻¹' D) ∩
      {u | expand Z (extract Z u) = u} := by
  ext u
  constructor
  · rintro ⟨z,hz,rfl⟩
    have e := expand_left h Z p hz
    exact ⟨mem_preimage.mpr (e.symm ▸ hz),congrArg _ e⟩
  intro e
  exact ⟨extract Z u,e.1,e.2⟩

omit [Fintype I] in
theorem expand_image (m : Measurable Z) (hd : MeasurableSet D)
    (p : ∀ z ∈ D, z.2 ∈ coords d I) [MeasurableEq (A × (I → SU2))] :
    MeasurableSet (expand Z '' D) := by
  rw [expand_set h Z p]
  exact ((extract_meas Z m) hd).inter (measurableSet_eq_fun
    ((expand_meas Z m).comp (extract_meas Z m)) measurable_id)

end KSVacuum.Atlas.ArrayChart
