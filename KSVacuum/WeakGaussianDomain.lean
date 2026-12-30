import KSVacuum.WeakGaussianSectionsFinite

/-!
# Spectral characterization of the physical form domain
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical InnerProductSpace Quaternion
namespace KSVacuum.Physical.FixedBox

variable {m N : ℕ} [NeZero N] {x u : ℝ}

namespace Resolution

open UniformGap (Domain Space includeState)
variable {hm : 1 < m} (d : Resolution hm N x u)

/-- A vector in the invariant Hilbert space has finite kinetic energy
exactly when its energy-weighted squared coefficients are summable. -/
theorem form_domain (hx : 0 < x) (v : Space N) :
    (∃ w : Domain N, includeState w = v) ↔
      Summable (fun i => d.S.level i * ‖⟪d.basis i,v⟫_ℂ‖^2) := by
  constructor
  · rintro ⟨w,rfl⟩
    simp_rw [d.basis_eq]
    exact (d.modes.energy w).summable
  intro h
  let a (i : ℕ) := d.S.level i * ‖⟪d.basis i,v⟫_ℂ‖^2
  have b : v.val ∈ Poly.sublevel (NeZero.pos N) hm .physical x u (∑' i, ‖a i‖) := by
    apply (Poly.sublevel_closed _ _ _ hx _ _).mem_of_tendsto (d.section_limit v)
    refine Eventually.of_forall fun s => ⟨d.sectionAt v s,rfl,?_⟩
    rw [← family_eq,d.section_energy]
    exact le_trans (sum_le_sum fun i _ => show a i ≤ ‖a i‖ by
      rw [Real.norm_eq_abs]; exact le_abs_self _)
      (h.norm.sum_le_tsum s (fun i _ => norm_nonneg _))
  obtain ⟨w,e,_⟩ := b
  exact ⟨w,Subtype.ext e⟩

/-- Coefficients of a Hilbert-space image imply membership in the form
domain. Absolute convergence follows from the mixed Parseval sum. -/
theorem of_coefficients (hx : 0 < x) (v y : Space N)
    (h : ∀ i, ⟪d.basis i,y⟫_ℂ = (d.S.level i : ℂ) * ⟪d.basis i,v⟫_ℂ) :
    ∃ w : Domain N, includeState w = v := by
  apply (d.form_domain hx v).mpr
  apply Summable.of_norm
  refine (d.basis.summable_inner_mul_inner v y).norm.congr ?_
  intro i
  rw [norm_mul,h i,norm_mul,Complex.norm_real,norm_inner_symm,norm_mul,
    Real.norm_of_nonneg (sq_nonneg _)]
  ring

end Resolution

end KSVacuum.Physical.FixedBox
