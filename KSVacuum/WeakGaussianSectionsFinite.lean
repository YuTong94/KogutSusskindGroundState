import KSVacuum.WeakGaussianBasis

/-!
# Finite spectral sections inside the physical form domain
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical InnerProductSpace Quaternion
namespace KSVacuum.Physical.FixedBox

variable {m N : ℕ} [NeZero N] {x u : ℝ}

namespace Resolution

open UniformGap (Domain Space includeState)
variable {hm : 1 < m} (d : Resolution hm N x u)

def sectionAt (v : Space N) (s : Finset ℕ) : Domain N :=
  ∑ i ∈ s, ⟪d.basis i,v⟫_ℂ • d.modes.v i

theorem section_coefficient (v : Space N) (s : Finset ℕ) (i : ℕ) :
    ⟪d.modes.v i,d.sectionAt v s⟫_ℂ = if i ∈ s then ⟪d.basis i,v⟫_ℂ else 0 := by
  rw [sectionAt,inner_sum]
  simp_rw [inner_smul_right (𝕜 := ℂ) (E := Domain N),orthonormal_iff_ite.mp d.modes.orth]
  simp

theorem section_energy (v : Space N) (s : Finset ℕ) :
    family hm N x u (d.sectionAt v s) =
      ∑ i ∈ s, d.S.level i * ‖⟪d.basis i,v⟫_ℂ‖^2 := by
  have h : ∀ i ∉ s, d.S.level i * ‖⟪d.modes.v i,d.sectionAt v s⟫_ℂ‖^2 = 0 := by
    intro i a
    simp [d.section_coefficient,a]
  rw [(d.modes.energy _).unique (hasSum_sum_of_ne_finset_zero h)]
  exact sum_congr rfl fun i a => by rw [d.section_coefficient,ite_eq_left a]

theorem include_section (v : Space N) (s : Finset ℕ) :
    includeState (d.sectionAt v s) = ∑ i ∈ s, d.basis.repr v i • d.basis i := by
  let f : Domain N →ₗ[ℂ] Space N := {
    toFun := includeState
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  change f (d.sectionAt v s) = _
  rw [sectionAt,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,d.basis.repr_apply_apply,d.basis_eq]
  rfl

theorem section_limit (v : Space N) :
    Tendsto (fun s => (d.sectionAt v s).val) atTop (𝓝 v.val) := by
  have t : Tendsto (fun s => includeState (d.sectionAt v s)) atTop (𝓝 v) := by
    simp_rw [include_section]
    exact d.basis.hasSum_repr v
  exact tendsto_subtype_rng.mp t

end Resolution

end KSVacuum.Physical.FixedBox
