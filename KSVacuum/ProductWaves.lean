import KSVacuum.LinkBasis
import KSVacuum.OrthonormalSum

/-!
# Tensor products of arbitrary one-link Haar L² states
-/

noncomputable section
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.Tensor
open Haar Initialization

variable {ι β : Type} [Fintype ι] [Fintype β]

abbrev Joint (ι : Type) [Fintype ι] := Lp ℂ 2 (Haar.product probability ι)

theorem product_memLp (f : ι → Single) :
    MemLp (fun x : ι → GroupQ => ∏ i, f i (x i)) 2 (Haar.product probability ι) := by
  have m : Measurable (fun x : ι → GroupQ => ∏ i, f i (x i)) :=
    Finset.measurable_prod _ fun i _ => (Lp.stronglyMeasurable _).measurable.comp (measurable_pi_apply i)
  rw [memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable]
  simp only [norm_prod,← prod_pow]
  exact Integrable.fintype_prod (f := fun i q => ‖f i q‖^2)
    (μ := fun _ => probability) (fun i =>
      (memLp_two_iff_integrable_sq_norm (Lp.stronglyMeasurable (f i)).aestronglyMeasurable).mp (Lp.memLp _))

def tensor (f : ι → Single) : Joint ι := (product_memLp f).toLp _

theorem tensor_ae (f : ι → Single) :
    ⇑(tensor f) =ᵐ[Haar.product probability ι] fun x => ∏ i, f i (x i) :=
  (product_memLp f).coeFn_toLp

theorem tensor_inner (f g : ι → Single) :
    ⟪tensor f,tensor g⟫_ℂ = ∏ i, ⟪f i,g i⟫_ℂ := by
  let t := fun (i : ι) (q : GroupQ) => ⟪f i q,g i q⟫_ℂ
  rw [L2.inner_def]
  calc
    _ = ∫ x, ∏ i, t i (x i) ∂Haar.product probability ι := by
      apply integral_congr_ae
      filter_upwards [tensor_ae f,tensor_ae g] with x a b
      rw [a,b]
      simp only [t,RCLike.inner_apply,map_prod,prod_mul_distrib]
    _ = _ := integral_fintype_prod_eq_prod (E := fun _ : ι => GroupQ) t

abbrev LocalMap (β : Type) [Fintype β] := EuclideanSpace ℂ β →ₗᵢ[ℂ] Single

def column (F : ι → LocalMap β) (a : ι → β) : Joint ι :=
  tensor (fun i => F i (EuclideanSpace.basisFun β ℂ (a i)))

theorem columns (F : ι → LocalMap β) : Orthonormal ℂ (column F) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro a b
  rw [column,column,tensor_inner]
  simp only [LinearIsometry.inner_map_map,(EuclideanSpace.basisFun β ℂ).inner_eq_ite]
  by_cases h : a = b
  · simp [h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

variable [DecidableEq ι]

def assemble (F : ι → LocalMap β) (v : EuclideanSpace ℂ (ι → β)) :=
  ∑ a, v a • column F a

theorem assemble_norm (F : ι → LocalMap β) (v : EuclideanSpace ℂ (ι → β)) :
    ‖assemble F v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq v]
  exact synthesis_sq (columns F) v.ofLp

end KSVacuum.Physical.Tensor
