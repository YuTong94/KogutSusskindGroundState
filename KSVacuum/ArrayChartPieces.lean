import KSVacuum.ArrayChartPullback

/-!
# The fixed-coordinate change maps exactly the two chart pieces
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Topology Set Metric
open scoped ContDiff ENNReal Classical
namespace KSVacuum.Atlas.ArrayChart

open Haar
variable {I : Type} [Fintype I] {d : ℝ} (h : LinkBox d)
  (g u : I → SU2) (x y : I → Color)
variable (f : (I → SU2) → (I → SU2))
variable {S : Set (I → SU2)} (p : S ⊆ region d g) (q : MapsTo f S (region d (f g)))

omit [Fintype I]
include h p q

theorem pull_image :
    pull d (f g) (f '' S) = relative g f '' pull d g S := by
  ext z
  constructor
  · rintro ⟨⟨u,hu,e⟩,hz⟩
    have a := put_read g u (p hu)
    refine ⟨read g u,⟨?_,read_mem g u (p hu)⟩,?_⟩
    · exact mem_preimage.mpr (a.symm ▸ hu)
    rw [relative,a,e,read_put h _ _ hz]
  rintro ⟨y,⟨hy,_⟩,rfl⟩
  have b := q hy
  refine ⟨⟨put g y,hy,?_⟩,read_mem _ _ b⟩
  exact (put_read _ _ b).symm

omit p in
theorem pull_inj (e : InjOn f S) : InjOn (relative g f) (pull d g S) := by
  intro x hx y hy w
  have a := congrArg (put (f g)) w
  rw [relative,relative,put_read _ _ (q hx.1),put_read _ _ (q hy.1)] at a
  have b := congrArg (read g) (e hx.1 hy.1 a)
  rwa [read_put h _ _ hx.2,read_put h _ _ hy.2] at b

end KSVacuum.Atlas.ArrayChart
