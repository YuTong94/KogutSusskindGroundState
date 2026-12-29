import KSVacuum.PhysicalUniformEigen
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The form eigenvectors are a Hilbert basis of the entire physical sector
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical InnerProductSpace Quaternion
namespace KSVacuum.Physical.UniformGap

variable {N : ℕ} [NeZero N] {x : ℝ}

abbrev Space (N : ℕ) [NeZero N] := ↥(invariant (NeZero.pos N))

def includeState (v : Domain N) : Space N := ⟨v.val,v.property.2⟩

/-- The polynomial projections preserve gauge invariance and land in the
strong derivative domain. -/
theorem dense (v : Space N) : ∃ u : ℕ → Domain N,
    Tendsto (fun n => includeState (u n)) atTop (𝓝 v) := by
  let u (n : ℕ) : Domain N := ⟨Poly.proj N n v.val,
    Poly.smooth_of_mem _ (Poly.proj_member n v.val),Poly.project_fixed n v.property⟩
  exact ⟨u,tendsto_subtype_rng.mpr (Poly.converges v.val)⟩

namespace Resolution
variable (d : Resolution N x)

def vectors (n : ℕ) : Space N := includeState (d.modes.v n)

theorem orth : Orthonormal ℂ d.vectors :=
  ⟨fun i => d.modes.orth.norm_eq_one i,
    fun _ _ h => d.modes.orth.inner_eq_zero h⟩

theorem no_missing_modes : (Submodule.span ℂ (Set.range d.vectors))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  have e (i : ℕ) : ⟪d.vectors i,v⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hv _
      (Submodule.subset_span (Set.mem_range_self i))
  obtain ⟨u,b⟩ := dense v
  have q (n : ℕ) : ‖includeState (u n)‖^2 ≤ ‖includeState (u n)-v‖^2 := by
    have k := d.orth.tsum_inner_products_le (includeState (u n) - v)
    simp only [inner_sub_right,e,sub_zero] at k
    exact (d.modes.norm (u n)).tsum_eq.symm.trans_le k
  have h := le_of_tendsto_of_tendsto (b.norm.pow 2)
    ((b.sub (tendsto_const_nhds (x := v))).norm.pow 2) (Eventually.of_forall q)
  rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
  change v = 0
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])

def basis : HilbertBasis ℕ ℂ (Space N) := by
  have : CompleteSpace (Space N) := (invariant_closed _).completeSpace_coe
  exact HilbertBasis.mkOfOrthogonalEqBot d.orth d.no_missing_modes

theorem basis_eq (n : ℕ) : d.basis n = includeState (d.modes.v n) := by
  have : CompleteSpace (Space N) := (invariant_closed _).completeSpace_coe
  rw [basis,HilbertBasis.coe_mkOfOrthogonalEqBot]
  rfl

end Resolution

end KSVacuum.Physical.UniformGap
