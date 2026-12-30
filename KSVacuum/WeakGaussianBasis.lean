import KSVacuum.WeakMaxwellFamily
import KSVacuum.PhysicalUniformComplete

/-!
# A complete basis for the pinned Hamiltonian on the invariant sector
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical InnerProductSpace Quaternion
namespace KSVacuum.Physical.FixedBox

variable {m N : ℕ} [NeZero N] {x u : ℝ}

/-- Test every ordered mode against the full finite-kinetic-energy domain. -/
structure Resolution {m : ℕ} (hm : 1 < m) (N : ℕ) [NeZero N] (x u : ℝ) where
  S : HeatSpectrum
  modes : SpectralForm (UniformGap.Domain N) (family hm N x u) S.level
  equation : ∀ i (v : UniformGap.Domain N), pair hm x u v (modes.v i) =
    (S.level i : ℂ) * ⟪v,modes.v i⟫_ℂ

theorem resolution (hm : 1 < m) (hN : 2 ≤ N) (hx : 0 < x) (hu : 0 ≤ u) :
    Nonempty (Resolution hm N x u) := by
  let p : Problem N m := ⟨hN,hm,.physical,x,u,hx,hu⟩
  refine ⟨⟨p.spectrum,⟨p.diagonal.v,p.diagonal.orth,p.diagonal.norm,?_⟩,?_⟩⟩
  · intro v
    rw [family_eq]
    exact p.diagonal.energy v
  exact p.eigen

namespace Resolution
variable {hm : 1 < m} (d : Resolution hm N x u)

theorem lowest :
    E₀ hm N x u = d.S.level 0 ∧ E₁ hm N x u = d.S.level 1 := by
  have h := Variational.spectrum d.modes
  exact ⟨h.1,h.2.1⟩

def vectors (i : ℕ) : UniformGap.Space N := UniformGap.includeState (d.modes.v i)

theorem orth : Orthonormal ℂ d.vectors :=
  ⟨fun i => d.modes.orth.norm_eq_one i,
    fun _ _ e => d.modes.orth.inner_eq_zero e⟩

/-- Bessel's bound on an orthogonal remainder becomes equality on the
dense smooth core. Thus no invariant vector is missed by the form modes. -/
theorem no_missing_modes : (Submodule.span ℂ (Set.range d.vectors))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  have h (i : ℕ) : ⟪d.vectors i,v⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hv _ (Submodule.subset_span (Set.mem_range_self i))
  obtain ⟨a,t⟩ := UniformGap.dense v
  have b (n : ℕ) : ‖UniformGap.includeState (a n)‖^2 ≤
      ‖UniformGap.includeState (a n)-v‖^2 := by
    have e := d.orth.tsum_inner_products_le (UniformGap.includeState (a n) - v)
    simp only [inner_sub_right,h,sub_zero] at e
    exact (d.modes.norm (a n)).tsum_eq.symm.trans_le e
  have z := le_of_tendsto_of_tendsto (t.norm.pow 2)
    ((t.sub (tendsto_const_nhds (x := v))).norm.pow 2) (Eventually.of_forall b)
  rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at z
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])

def basis : HilbertBasis ℕ ℂ (UniformGap.Space N) := by
  have : CompleteSpace (UniformGap.Space N) := (invariant_closed _).completeSpace_coe
  exact HilbertBasis.mkOfOrthogonalEqBot d.orth d.no_missing_modes

theorem basis_eq (i : ℕ) : d.basis i = UniformGap.includeState (d.modes.v i) := by
  have : CompleteSpace (UniformGap.Space N) := (invariant_closed _).completeSpace_coe
  rw [basis,HilbertBasis.coe_mkOfOrthogonalEqBot]
  rfl

end Resolution

end KSVacuum.Physical.FixedBox
