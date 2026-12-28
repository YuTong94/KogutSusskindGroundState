import KSVacuum.LinkPolynomials

/-!
# A Haar orthonormal basis on one link

Representatives are continuous. Full support gives uniqueness even
though the vectors are constructed in L².
-/

noncomputable section
open Finset MeasureTheory Module
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.Tensor
open Test Haar

def toWave : Functions₁ →L[ℂ] Single := ContinuousMap.toLp _ _ _
def subspace (n : ℕ) := (polys n).map toWave.toLinearMap

instance finite_subspace (n : ℕ) : FiniteDimensional ℂ (subspace n) := by
  unfold subspace
  infer_instance

abbrev Idx (n : ℕ) := Fin (finrank ℂ (subspace n))

theorem size (n : ℕ) : Fintype.card (Idx n) ≤ (n+1)^4 := by
  rw [Fintype.card_fin]
  exact (Submodule.finrank_map_le _ _).trans (polys_dim _)

variable {n : ℕ}

def basis (n : ℕ) : OrthonormalBasis (Idx n) ℂ (subspace n) :=
  stdOrthonormalBasis ℂ _

theorem polynomial (i : Idx n) :
    ∃ f ∈ polys n, toWave f = (basis n i).val := (basis n i).property

def phi (i : Idx n) := (polynomial i).choose

theorem phi_mem (i : Idx n) : phi i ∈ polys n := (polynomial i).choose_spec.1

theorem phi_wave (i : Idx n) : toWave (phi i) = (basis n i).val := (polynomial i).choose_spec.2

theorem phi_ortho (i j : Idx n) :
    ∫ q, phi j q * conj (phi i q) ∂probability = if i = j then 1 else 0 := by
  rw [← (basis n).inner_eq_ite i j]
  change _ = ⟪(basis n i).val,(basis n j).val⟫_ℂ
  rw [← phi_wave,← phi_wave,L2.inner_def]
  have h (k : Idx n) : ⇑(toWave (phi k)) =ᵐ[probability] phi k := ContinuousMap.coeFn_toLp _ _
  apply integral_congr_ae
  filter_upwards [h i,h j] with q u v
  rw [u,v,RCLike.inner_apply]

theorem expand {f : Functions₁} (h : f ∈ polys n) :
    ∃ c : Idx n → ℂ, ∀ q, f q = ∑ i, c i * phi i q := by
  let v : subspace n := ⟨toWave f, f,h,rfl⟩
  let c : Idx n → ℂ := (basis n).repr v
  have e : ∑ i, c i • phi i = f := by
    apply (show Function.Injective toWave from ContinuousMap.toLp_injective probability)
    rw [map_sum]
    simp_rw [map_smul,phi_wave]
    exact (Submodule.coe_sum _ _ _).symm.trans (congrArg Subtype.val ((basis n).sum_repr v))
  refine ⟨c,fun q => ?_⟩
  simpa only [sum_apply,smul_apply,smul_eq_mul] using DFunLike.congr_fun e.symm q

theorem exists_index (n : ℕ) : Nonempty (Idx n) := by
  by_contra! h
  obtain ⟨c,hc⟩ := expand (const_mem n)
  have k := hc 1
  simp at k

end KSVacuum.Physical.Tensor
