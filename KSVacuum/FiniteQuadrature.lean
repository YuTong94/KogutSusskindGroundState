import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Exact positive quadrature for continuous moments

Apply Carathéodory's theorem to the vector of moments. Compactness
keeps the integral in the convex hull. This argument gives a bound on
the number of nodes, with no claim about computing them.
-/

noncomputable section
open Module MeasureTheory Set
namespace KSVacuum.Quadrature

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [CompactSpace X] {f : X → E}

def weights (n : ℕ) : Set (Fin n → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

theorem weights_compact (n : ℕ) : IsCompact (weights n) := by
  have c : IsClosed (weights n) := by
    unfold weights
    simp only [ofPred_and,ofPred_forall]
    exact (isClosed_iInter (fun i : Fin n =>
      isClosed_le continuous_const (continuous_apply i))).inter
        (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)
  apply (isCompact_Icc (a := (0:Fin n → ℝ)) (b := 1)).of_isClosed_subset c
  intro w hw
  exact ⟨hw.1,fun i => (Finset.single_le_sum (f := w) (fun j _ => hw.1 j)
    (Finset.mem_univ i)).trans_eq hw.2⟩

def mix (f : X → E) (n : ℕ) (p : (Fin n → X) × weights n) :=
  ∑ i, p.2.val i • f (p.1 i)

omit [FiniteDimensional ℝ E] in
theorem mixture_compact (hf : Continuous f) (n : ℕ) : IsCompact (range (mix f n)) := by
  let : CompactSpace (weights n) := isCompact_iff_compactSpace.mp (weights_compact n)
  apply isCompact_range
  unfold mix
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd)).smul
      (hf.comp ((continuous_apply i).comp continuous_fst))

theorem size {ι : Type} [Fintype ι] {z : ι → E} (hz : AffineIndependent ℝ z) :
    Fintype.card ι ≤ finrank ℝ E + 1 :=
  hz.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) _)

theorem hull (hf : Continuous f) : IsCompact (convexHull ℝ (range f)) := by
  have e : convexHull ℝ (range f) =
      ⋃ n ∈ Iic (finrank ℝ E + 1), range (mix f n) := by
    ext x
    simp only [mem_iUnion,mem_Iic,exists_prop,mem_range]
    constructor
    · intro hx
      obtain ⟨ι,inst,z,w,hz,hi,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have h : ∀ i, ∃ u, f u = z i := fun i => hz (mem_range_self _)
      choose y hy using h
      let r := (Fintype.equivFin ι).symm
      refine ⟨_,size hi,⟨fun i => y (r i),⟨fun i => w (r i),fun i => (hw _).le,
        (r.sum_comp w).trans hs⟩⟩,?_⟩
      simp only [mix,hy]
      exact (r.sum_comp (fun i => w i • z i)).trans he
    · rintro ⟨n,_,p,rfl⟩
      exact (convex_convexHull ℝ (range f)).sum_mem
        (fun i _ => p.2.property.1 i) p.2.property.2
        (fun i _ => subset_convexHull ℝ _ (mem_range_self _))
  rw [e]
  exact (finite_Iic _).isCompact_biUnion fun n _ => mixture_compact hf n

theorem positive [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (hf : Continuous f) :
    ∃ (ι : Type) (_ : Fintype ι) (y : ι → X) (w : ι → ℝ),
      Fintype.card ι ≤ finrank ℝ E + 1 ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      ∑ i, w i • f (y i) = ∫ x, f x ∂μ := by
  have h : ∫ x, f x ∂μ ∈ convexHull ℝ (range f) :=
    (convex_convexHull ℝ _).integral_mem (hull hf).isClosed
      (Filter.Eventually.of_forall fun x => subset_convexHull ℝ _ (mem_range_self x))
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  obtain ⟨ι,inst,z,w,hz,hi,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull h
  have k : ∀ i, ∃ u, f u = z i := fun i => hz (mem_range_self _)
  choose y hy using k
  exact ⟨ι,inst,y,w,size hi,hw,hs,by simp only [hy,he]⟩

end KSVacuum.Quadrature
