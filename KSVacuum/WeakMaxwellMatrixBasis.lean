import KSVacuum.WeakMaxwellMatrixSubspace
import KSVacuum.WeakMaxwellMatrixSpectrum

/-!
# Corresponding Hilbert bases on the two full invariant sectors, including the pins
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Physical.FixedBox.Fundamental

open UniformGap.MatrixModel Haar
open scoped ComplexConjugate InnerProductSpace
variable {N m : ℕ}
open UniformGap

theorem lift_basis {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {P : H → ℝ} {level : ℕ → ℝ} (d : SpectralForm H P level) (e : H →ₗᵢ[ℂ] K)
    (dense : ∀ v, ∃ u : ℕ → H, Tendsto (fun n => e (u n)) atTop (𝓝 v)) :
    ∃ b : HilbertBasis ℕ ℂ K, ∀ i, b i = e (d.v i) := by
  have o := d.orth.comp_linearIsometry e
  suffices h : (Submodule.span ℂ (Set.range (e ∘ d.v)))ᗮ = ⊥ by
    refine ⟨HilbertBasis.mkOfOrthogonalEqBot o h,fun i => ?_⟩
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    rfl
  apply eq_bot_iff.mpr
  intro v hv
  have hv₀ (i : ℕ) : ⟪e (d.v i),v⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hv _
      (Submodule.subset_span (Set.mem_range_self i))
  obtain ⟨u,h⟩ := dense v
  have b (j : ℕ) : ‖e (u j)‖^2 ≤ ‖e (u j) - v‖^2 := by
    have t := o.tsum_inner_products_le (e (u j) - v)
    simp only [Function.comp_apply,inner_sub_right,hv₀,sub_zero,e.inner_map_map] at t
    rw [e.norm_map]
    exact (d.norm (u j)).tsum_eq.symm.trans_le t
  have q := le_of_tendsto_of_tendsto (h.norm.pow 2)
    ((h.sub (tendsto_const_nhds (x := v))).norm.pow 2) (Eventually.of_forall b)
  rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at q
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])

variable [NeZero N] (hm : 1 < m) {x u : ℝ}

/-- The same eigenvalues with multiplicity and corresponding Hilbert
bases in the Haar spaces, also along the two pinned path segments. -/
theorem matrix_basis (n : Size N) (hx : 0 < x) (hu : 0 ≤ u) :
    ∃ (S : HeatSpectrum)
      (p : SpectralForm (Domain N) (family hm N x u) S.level)
      (q : SpectralForm (MatrixState N) (matrixEnergy hm N x u) S.level)
      (b : HilbertBasis ℕ ℂ (Space N)) (c : HilbertBasis ℕ ℂ (MatrixSpace N)),
      (∀ i, b i = includeState (p.v i)) ∧
      (∀ i, c i = embedMatrix (q.v i)) ∧
      (∀ i, c i = gaugeEquiv N (b i)) ∧
      Variational.gap (matrixEnergy hm N x u) = S.gap := by
  have : CompleteSpace (Space N) := (invariant_closed _).completeSpace_coe
  have : CompleteSpace (MatrixSpace N) := (matrixInvariant_closed _).completeSpace_coe
  obtain ⟨S,⟨p⟩,_⟩ := spectrum hm n hx hu
  let q := transportSpectrum (physicalEquiv N) (matrixEnergy_eq hm x u) p
  let e : Domain N →ₗᵢ[ℂ] Space N :=
    ⟨⟨⟨includeState,fun _ _ => rfl⟩,fun _ _ => rfl⟩,fun _ => rfl⟩
  let f : MatrixState N →ₗᵢ[ℂ] MatrixSpace N :=
    ⟨⟨⟨embedMatrix,fun _ _ => rfl⟩,fun _ _ => rfl⟩,fun _ => rfl⟩
  obtain ⟨b,hb⟩ := lift_basis p e UniformGap.dense
  obtain ⟨c,hc⟩ := lift_basis q f matrix_dense
  refine ⟨S,p,q,b,c,hb,hc,fun i => ?_,(Variational.spectrum q).2.2⟩
  rw [hb,hc]
  rfl

end KSVacuum.Physical.FixedBox.Fundamental
