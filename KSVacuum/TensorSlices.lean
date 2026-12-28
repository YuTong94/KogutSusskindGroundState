import KSVacuum.ProductWaves

/-!
# Inner products when one local conversion changes

Group all strings with the same untouched digits. Distinct groups
are orthogonal and each remaining inner product is a one-link one.
-/

noncomputable section
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.Tensor
open Haar Initialization

variable {ι β : Type} [Fintype ι] [Fintype β]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable [DecidableEq ι] (i : ι) {F G : ι → LocalMapFor μ β}

abbrev Others (i : ι) (β : Type) := {j : ι // j ≠ i} → β

def joinAt (t : Others i β) (b : β) : ι → β :=
  (Equiv.piSplitAt i (fun _ => β)).symm (b,t)

omit [Fintype ι] [Fintype β] in
theorem join_same (t : Others i β) (b : β) : joinAt i t b i = b := by
  exact congrArg Prod.fst ((Equiv.piSplitAt i (fun _ => β)).apply_symm_apply (b,t))

omit [Fintype ι] [Fintype β] in
theorem join_other (t : Others i β) (b : β) (j : {j : ι // j ≠ i}) :
    joinAt i t b j = t j := by
  exact congrFun (congrArg Prod.snd ((Equiv.piSplitAt i (fun _ => β)).apply_symm_apply (b,t))) j

theorem mixed_column (h : ∀ j ≠ i, F j = G j) (t u : Others i β) (a b : β) [DecidableEq β] :
    ⟪column F (joinAt i t a),column G (joinAt i u b)⟫_ℂ =
    if t = u then ⟪F i (EuclideanSpace.basisFun β ℂ a),G i (EuclideanSpace.basisFun β ℂ b)⟫_ℂ
    else 0 := by
  rw [column,column,tensor_inner]
  split
  next e =>
    subst u
    rw [prod_eq_single_of_mem i (mem_univ _),join_same,join_same]
    intro j _ hj
    rw [h j hj,join_other i t a ⟨j,hj⟩,join_other i t b ⟨j,hj⟩,
      LinearIsometry.inner_map_map,inner_self_eq_norm_sq_to_K,
      (EuclideanSpace.basisFun β ℂ).norm_eq_one]
    simp
  next e =>
    obtain ⟨j,hj⟩ := Function.ne_iff.mp e
    apply prod_eq_zero (mem_univ j.val)
    rw [h j.val j.property,join_other,join_other,LinearIsometry.inner_map_map,
      (EuclideanSpace.basisFun β ℂ).inner_eq_ite,ite_eq_right hj]

def slice (v : EuclideanSpace ℂ (ι → β)) (t : Others i β) : EuclideanSpace ℂ β :=
  WithLp.toLp 2 (fun b => v (joinAt i t b))

theorem reindex_sum {M : Type} [AddCommMonoid M] (f : (ι → β) → M) :
    ∑ a, f a = ∑ t, ∑ b, f (joinAt i t b) := by
  rw [← Equiv.sum_comp (Equiv.piSplitAt i (fun _ => β)).symm f,
    Fintype.sum_prod_type,sum_comm]
  rfl

theorem slice_energy (v : EuclideanSpace ℂ (ι → β)) :
    ∑ t, ‖slice i v t‖^2 = ‖v‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  exact (reindex_sum i (fun a => ‖v a‖^2)).symm

end KSVacuum.Physical.Tensor
