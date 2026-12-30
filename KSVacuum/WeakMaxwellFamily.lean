import KSVacuum.PhysicalUniformSpectrum
import KSVacuum.UniformGap

/-!
# The physical Hamiltonian with the two smoothed winding pins
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Physical.FixedBox

variable {m N : ℕ} [NeZero N] {x X u c : ℝ}
variable (hm : 1 < m)

/-- Equation (1) of KS_vacuum in inverse side-length units.
Here `pin` uses `Plan.manuscript` and `Smoothing.profile`. -/
def family (N : ℕ) [NeZero N] (x u : ℝ) (z : UniformGap.Domain N) :=
  x/2 * casimir z +
  2*(N:ℝ)^2/x * expectation (UniformGap.plaquettes N) z.val +
  u/x * expectation (pin (NeZero.pos N) hm) z.val

def E₀ (N : ℕ) [NeZero N] (x u : ℝ) := Variational.first (family hm N x u)

def E₁ (N : ℕ) [NeZero N] (x u : ℝ) := Variational.second (family hm N x u)

theorem family_eq (N : ℕ) [NeZero N] (x u : ℝ) :
    family hm N x u = form (NeZero.pos N) hm .physical x u := by
  funext z
  rw [family,form,UniformGap.magnetic_part]
  ring

theorem difference (N : ℕ) [NeZero N] (x u : ℝ) :
    E₁ hm N x u - E₀ hm N x u = gap (NeZero.pos N) hm x u := by
  rw [E₁,E₀,family_eq]
  rfl

/-- Both variational levels are the ordered physical levels counted
with multiplicity. The diagonalization is over the entire form domain. -/
theorem spectrum (n : Size N) (hx : 0 < x) (hu : 0 ≤ u) :
    ∃ S : HeatSpectrum,
      Nonempty (SpectralForm (UniformGap.Domain N) (family hm N x u) S.level) ∧
      E₀ hm N x u = S.level 0 ∧ E₁ hm N x u = S.level 1 := by
  obtain ⟨S,⟨d⟩⟩ := diagonal_exists (NeZero.pos N) (by have := n.four; omega)
    hm .physical hx hu
  rw [E₀,E₁,family_eq]
  have e := Variational.spectrum d
  exact ⟨S,⟨d⟩,e.1,e.2.1⟩

/-- The final operator is X times the Hamiltonian in units of g². -/
theorem target (hX : 0 < X) (z : UniformGap.Domain N) :
    family hm N X 0 z = X * UniformGap.quadratic N X z := by
  rw [family_eq,UniformGap.quadratic_eq hm hX,mul_div_cancel₀ _ hX.ne']

theorem target_difference (n : Size N) (hX : 0 < X) :
    E₁ hm N X 0 - E₀ hm N X 0 =
      X * (UniformGap.E₁ N X - UniformGap.E₀ N X) := by
  rw [difference,UniformGap.difference (by have := n.four; omega) hm hX,
    mul_div_cancel₀ _ hX.ne']

end KSVacuum.Physical.FixedBox
