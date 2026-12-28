import KSVacuum.HopfPolar

/-!
# Products of one-link matrices and their common-space amplitudes
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

open Physical Physical.Tensor Finset
open scoped InnerProductSpace ComplexConjugate
variable {ι β γ Ω : Type} [Fintype ι] [Fintype β] [Fintype γ] [DecidableEq ι]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def assembleIso (ι : Type) [Fintype ι] [DecidableEq ι] (F : LocalMapFor μ β) :
    EuclideanSpace ℂ (ι → β) →ₗᵢ[ℂ] JointFor μ ι where
  toFun := assemble (fun _ => F)
  map_add' v w := by simp [assemble,add_smul,sum_add_distrib]
  map_smul' c v := by simp [assemble,smul_sum,mul_smul]
  norm_map' := assemble_norm _

theorem assemble_ae (F : LocalMapFor μ β) (f : β → Ω → ℂ)
    (h : ∀ b, ⇑(F (EuclideanSpace.basisFun β ℂ b)) =ᵐ[μ] f b)
    (v : EuclideanSpace ℂ (ι → β)) :
    ⇑(assembleIso ι F v) =ᵐ[Haar.product μ ι]
      fun x => ∑ i, v i * ∏ j, f (i j) (x j) := by
  let V (a : ι → β) := column (fun _ => F) a
  have p (a : ι → β) : ⇑(V a) =ᵐ[Haar.product μ ι] fun x => ∏ j, f (a j) (x j) := by
    have e (j : ι) := (measurePreserving_eval (fun _ : ι => μ) j).quasiMeasurePreserving.ae_eq_comp
      (h (a j))
    refine (tensor_ae (fun j => F (EuclideanSpace.basisFun β ℂ (a j)))).trans ?_
    filter_upwards [ae_all_iff.mpr e] with x hx
    exact prod_congr rfl fun j _ => hx j
  have r (a : ι → β) : ⇑(v a • V a) =ᵐ[Haar.product μ ι] fun x =>
      v a * ∏ j, f (a j) (x j) := by
    filter_upwards [Lp.coeFn_smul (v a) (V a),p a] with x e l
    rw [e,Pi.smul_apply,l,smul_eq_mul]
  change ⇑(∑ a, v a • V a) =ᵐ[Haar.product μ ι] _
  filter_upwards [Lp.coeFn_finsetSum univ (fun a => v a • V a),ae_all_iff.mpr r] with x e l
  rw [e,Finset.sum_apply]
  exact sum_congr rfl fun a _ => l a

abbrev Local (β γ : Type) [Fintype β] [Fintype γ] :=
  EuclideanSpace ℂ β →ₗᵢ[ℂ] EuclideanSpace ℂ γ

def columnVector (W : Local β γ) (i : ι → β) : EuclideanSpace ℂ (ι → γ) :=
  WithLp.toLp 2 fun p => ∏ j, W (EuclideanSpace.basisFun β ℂ (i j)) (p j)

theorem column_inner (W : Local β γ) (a b : ι → β) :
    ⟪columnVector W a,columnVector W b⟫_ℂ =
      ∏ j, ⟪EuclideanSpace.basisFun β ℂ (a j),EuclideanSpace.basisFun β ℂ (b j)⟫_ℂ := by
  have l (j : ι) := W.inner_map_map (EuclideanSpace.basisFun β ℂ (a j))
    (EuclideanSpace.basisFun β ℂ (b j))
  rw [PiLp.inner_apply]
  simp_rw [← l,PiLp.inner_apply]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro p _
  simp only [columnVector,WithLp.ofLp_toLp,RCLike.inner_apply,map_prod,prod_mul_distrib]

theorem ortho_columns (W : Local β γ) : Orthonormal ℂ (columnVector (ι := ι) W) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro a b
  rw [column_inner]
  simp only [(EuclideanSpace.basisFun β ℂ).inner_eq_ite]
  by_cases h : a = b
  · simp [h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

def tensorIso (ι : Type) [Fintype ι] [DecidableEq ι] (W : Local β γ) :
    Local (ι → β) (ι → γ) where
  toFun v := ∑ i, v i • columnVector W i
  map_add' v w := by simp [add_smul,sum_add_distrib]
  map_smul' c v := by simp [smul_sum,mul_smul]
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq v]
    exact Initialization.synthesis_sq (ortho_columns W) v.ofLp

end KSVacuum.Quadrature.Hopf
