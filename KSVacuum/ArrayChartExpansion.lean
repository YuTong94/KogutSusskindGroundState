import KSVacuum.ArrayChartFree

/-!
# Haar substitution in the second coordinate with a measurable parent-dependent origin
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

include h

omit [Fintype I] [MeasurableSpace A] in
theorem pull_expand (p : ∀ z ∈ D, z.2 ∈ coords d I) (a : A) :
    pull d (Z a) (along (expand Z '' D) a) = along D a := by
  rw [expand_slice]
  ext y
  constructor
  · rintro ⟨⟨x,hx,t⟩,hy⟩
    have e := congrArg (read (Z a)) t
    rw [read_put h _ x (p (a,x) hx),read_put h _ y hy] at e
    exact e ▸ hx
  intro hy
  exact ⟨⟨y,hy,rfl⟩,p (a,y) hy⟩

theorem free_substitution {μ : Measure A} [MeasurableEq (A × (I → SU2))]
    (m : Measurable Z) (hd : MeasurableSet D)
    (p : ∀ z ∈ D, z.2 ∈ coords d I) {F : A × (I → SU2) → ℝ≥0∞}
    (hF : AEMeasurable F ((μ.prod (Haar.product linkHaar I)).restrict (expand Z '' D))) :
    (∫⁻ z in expand Z '' D, F z ∂μ.prod (Haar.product linkHaar I)) =
      ∫⁻ a, ∫⁻ y in along D a, weight d y * F (expand Z (a,y)) ∂volume ∂μ := by
  have v := expand_image h Z m hd p
  rw [along_integral v hF]
  apply lintegral_congr
  intro a
  have l : along (expand Z '' D) a ⊆ region d (Z a) := by
    rw [expand_slice]
    rintro _ ⟨y,hy,rfl⟩
    exact put_mem h _ _ (p (a,y) hy)
  rw [chart_integral h (Z a) (along_meas v a) l,pull_expand h Z p]
  rfl

end KSVacuum.Atlas.ArrayChart
