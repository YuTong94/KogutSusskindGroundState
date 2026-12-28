import KSVacuum.TensorSlices

/-!
# Exact expression for the squared one-factor replacement error
-/

noncomputable section
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.Tensor
open Haar Initialization

variable {ι β : Type} [Fintype ι] [Fintype β]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable [DecidableEq ι] (i : ι) {F G : ι → LocalMapFor μ β}

variable (v : EuclideanSpace ℂ (ι → β))

def rowWave (F : ι → LocalMapFor μ β) (t : Others i β) :=
  ∑ b, v (joinAt i t b) • column F (joinAt i t b)

omit [Fintype ι] in
omit [IsProbabilityMeasure μ] in
theorem row_apply (U : LocalMapFor μ β) (t : Others i β) :
    U (slice i v t) = ∑ b, v (joinAt i t b) • U (EuclideanSpace.basisFun β ℂ b) := by
  have k := congrArg (fun x => U x) ((EuclideanSpace.basisFun β ℂ).sum_repr (slice i v t))
  simp only [map_sum,map_smul,EuclideanSpace.basisFun_repr] at k
  exact k.symm

theorem inner_row (h : ∀ j ≠ i, F j = G j) (t u : Others i β) [DecidableEq β] :
    ⟪rowWave i v F t,rowWave i v G u⟫_ℂ =
      if t = u then ⟪F i (slice i v t),G i (slice i v u)⟫_ℂ else 0 := by
  rw [row_apply,row_apply]
  unfold rowWave
  simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,mixed_column i h]
  by_cases e : t = u <;> simp [e]

theorem inner_replacement (h : ∀ j ≠ i, F j = G j) :
    ⟪assemble F v,assemble G v⟫_ℂ = ∑ t, ⟪F i (slice i v t),G i (slice i v t)⟫_ℂ := by
  classical
  have e (L : ι → LocalMapFor μ β) : assemble L v = ∑ t, rowWave i v L t :=
    reindex_sum i (fun a => v a • column L a)
  rw [e,e,sum_inner]
  refine sum_congr rfl fun t _ => ?_
  simp only [inner_sum,inner_row i v h]
  simp

theorem replacement_sq (h : ∀ j ≠ i, F j = G j) :
    ‖assemble F v - assemble G v‖^2 =
      ∑ t, ‖F i (slice i v t) - G i (slice i v t)‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have k (a : JointFor μ ι) : (‖a‖^2 : ℝ) = ⟪a,a⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have q (a : (Lp ℂ 2 μ)) : (‖a‖^2 : ℝ) = ⟪a,a⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  simp only [k,q,inner_sub_left,inner_sub_right,
    inner_replacement i v (F := F) (G := F) (fun _ _ => rfl),
    inner_replacement i v (F := G) (G := G) (fun _ _ => rfl),
    inner_replacement i v h,inner_replacement i v (F := G) (G := F) (fun j hj => (h j hj).symm),
    sum_sub_distrib]

theorem replace_at {δ : ℝ} (h0 : 0 ≤ δ) (h : ∀ j ≠ i, F j = G j)
    (hδ : ∀ x, ‖F i x - G i x‖ ≤ δ*‖x‖) :
    ‖assemble F v - assemble G v‖ ≤ δ * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [replacement_sq i v h,mul_pow,← slice_energy i v,mul_sum]
  refine sum_le_sum fun t _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hδ _) _

end KSVacuum.Physical.Tensor
