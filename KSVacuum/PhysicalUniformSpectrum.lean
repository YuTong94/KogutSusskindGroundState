import KSVacuum.PhysicalUniformForm
import KSVacuum.PhysicalSpectrum

/-!
# Ordered physical levels counted with multiplicity in the normalized units
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical InnerProductSpace Quaternion
namespace KSVacuum.Physical.UniformGap

variable {m N : ℕ} [NeZero N] {x : ℝ} {hm : 1 < m}
  {S : HeatSpectrum}

/-- Rescaling energies by x⁻¹ is equivalent to rescaling the heat clock. -/
def rescale (S : HeatSpectrum) (hx : 0 < x) : HeatSpectrum where
  level i := S.level i / x
  ordered _ _ e := div_le_div_of_nonneg_right (S.ordered e) hx.le
  heat t ht := by
    refine (S.heat (t / x) (div_pos ht hx)).congr fun i => ?_
    congr 1
    ring

/-- Norm and energy expansions use all modes, with no cutoff on link spins. -/
def expansion (hx : 0 < x) (d : Diagonal (NeZero.pos N) hm .physical x 0 S) :
    SpectralForm (Domain N) (quadratic N x) (rescale S hx).level where
  v := d.v
  orth := d.orth
  norm := d.norm
  energy v := by
    rw [quadratic_eq hm hx]
    refine ((d.energy v).div_const x).congr_fun fun i => ?_
    change S.level i / x * ‖⟪d.v i,v⟫_ℂ‖^2 = S.level i * ‖⟪d.v i,v⟫_ℂ‖^2 / x
    ring

theorem levels (hx : 0 < x) (d : Diagonal (NeZero.pos N) hm .physical x 0 S) :
    E₀ N x = S.level 0 / x ∧ E₁ N x = S.level 1 / x := by
  have e := Variational.spectrum (expansion hx d)
  exact ⟨e.1,e.2.1⟩

theorem difference (hN : 2 ≤ N) (hm : 1 < m) (hx : 0 < x) :
    E₁ N x - E₀ N x = gap (NeZero.pos N) hm x 0 / x := by
  obtain ⟨s,⟨d⟩⟩ := diagonal_exists (NeZero.pos N) hN hm .physical hx (le_refl 0)
  obtain ⟨a,b⟩ := levels hx d
  rw [a,b,gap_eq (NeZero.pos N) hm d,HeatSpectrum.gap,sub_div]

end KSVacuum.Physical.UniformGap
