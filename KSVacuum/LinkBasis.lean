import KSVacuum.PWBasis

/-!
# The Peter–Weyl basis on a link in the lattice register
-/

noncomputable section
open Finset MeasureTheory Module
open scoped InnerProductSpace ComplexConjugate
namespace KSVacuum.Physical.Tensor
open Test Haar

abbrev Idx (n : ℕ) := PW.Label n

theorem size_exact (n : ℕ) : Fintype.card (Idx n) = ∑ q ∈ range (n+1), (q+1)^2 :=
  PW.label_count n

theorem size_cubic (n : ℕ) : Fintype.card (Idx n) ≤ (n+1)^3 :=
  (PW.dimension n).trans_le (PW.cubic n)

theorem size (n : ℕ) : Fintype.card (Idx n) ≤ (n+1)^4 :=
  (size_cubic n).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))

variable {n : ℕ}

def basis (n : ℕ) : OrthonormalBasis (Idx n) ℂ (subspace n) :=
  PW.basis n

theorem polynomial (i : Idx n) :
    ∃ f ∈ polys n, toWave f = (basis n i).val := (basis n i).property

def phi (i : Idx n) := PW.function i

theorem phi_mem (i : Idx n) : phi i ∈ polys n := PW.function_mem i

theorem phi_wave (i : Idx n) : toWave (phi i) = (basis n i).val := by
  rw [basis,PW.basis_apply]
  rfl

theorem phi_formula (i : Idx n) (q : GroupQ) :
    phi i q = let k := i.1.val
    let r := i.2.1.val
    let s := i.2.2.val
    (Real.sqrt (((k:ℝ)+1)*k.choose s/k.choose r):ℂ) * (PW.occupation i.2.2 q).coeff r :=
  PW.formula _ _ _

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
