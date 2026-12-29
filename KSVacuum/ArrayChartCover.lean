import KSVacuum.ArrayChartSubstitution

/-!
# Countable disjoint chart cover of any regular Borel set
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Topology Set Metric
open scoped ContDiff ENNReal Classical
namespace KSVacuum.Atlas.ArrayChart

open Haar
variable {I : Type} [Fintype I] {d : ℝ} (h : LinkBox d)
  (g u : I → SU2) (x y : I → Color)
variable (f : (I → SU2) → (I → SU2))
variable {S : Set (I → SU2)}

include h in
theorem cover (hs : MeasurableSet S) (a : ∀ u ∈ S, Regular f u) :
    ∃ (g : ℕ → I → SU2) (s : ℕ → Set (I → SU2)), (⋃ n, s n) = S ∧
      Pairwise (Function.onFun Disjoint s) ∧ ∀ n, MeasurableSet (s n) ∧ s n ⊆ S ∧
      s n ⊆ region d (g n) ∧ MapsTo f (s n) (region d (f (g n))) := by
  let U := fun u => interior (region d u ∩ f ⁻¹' region d (f u))
  have c : S ⊆ ⋃ u, U u := by
    intro u hu
    exact mem_iUnion.mpr ⟨u,mem_interior_iff_mem_nhds.mpr
      (inter_mem (region_mem h u) ((a u hu).continuous.preimage_mem_nhds (region_mem h _)))⟩
  have l : IsLindelof S := IsLindelof.of_coe
  obtain ⟨g,w⟩ := l.indexed_countable_subcover U (fun _ => isOpen_interior) c
  let s (n : ℕ) := S ∩ U (g n)
  refine ⟨g,disjointed s,?_,disjoint_disjointed _,fun n => ?_⟩
  · rw [iUnion_disjointed]
    exact Set.Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
      (fun u hu => by
        obtain ⟨n,t⟩ := mem_iUnion.mp (w hu)
        exact mem_iUnion.mpr ⟨n,hu,t⟩)
  have i : disjointed s n ⊆ s n := disjointed_le _ _
  exact ⟨MeasurableSet.disjointed (fun _ => hs.inter isOpen_interior.measurableSet) n,
    fun _ e => (i e).1,fun _ e => (interior_subset (i e).2).1,
    fun _ e => (interior_subset (i e).2).2⟩

omit [Fintype I] in
theorem pieces_image {s : ℕ → Set (I → SU2)} (p : Pairwise (Function.onFun Disjoint s))
    (w : ∀ i, s i ⊆ S) (e : InjOn f S) :
    Pairwise (Function.onFun Disjoint fun i => f '' s i) := by
  intro i j h
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,t⟩
  obtain rfl := e (w j hy) (w i hx) t
  exact disjoint_left.mp (p h) hx hy

end KSVacuum.Atlas.ArrayChart
