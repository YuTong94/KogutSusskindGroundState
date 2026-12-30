import KSVacuum.PhysicalPinnedHamiltonian
import KSVacuum.WeakGaussianDomain

/-!
# Intrinsic weak characterization and uniqueness of the pinned Hamiltonian
-/

noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace ComplexConjugate LinearPMap
namespace KSVacuum.Physical.FixedBox.Resolution

open UniformGap (Domain Space includeState)
variable {m N : ℕ} [NeZero N] {x u : ℝ} {hm : 1 < m} (d : Resolution hm N x u)

/-- In the graph of the maximal operator, the input lies in the physical
form domain, and the output represents its polarized form against all tests.
Conversely these two conditions characterize every graph pair. -/
theorem graph_iff (hx : 0 < x) (v y : Space N) :
    (v,y) ∈ d.hamiltonian.graph ↔ ∃ w : Domain N, includeState w = v ∧
      ∀ a : Domain N, pair hm x u a w = ⟪includeState a,y⟫_ℂ := by
  constructor
  · intro h
    obtain ⟨w,rfl⟩ := d.of_coefficients hx v y ((d.coefficients v y).mp h)
    exact ⟨w,rfl,(d.form_tests w y).mp h⟩
  rintro ⟨w,rfl,h⟩
  exact (d.form_tests w y).mpr h

/-- The operator is independent of the diagonalization. -/
theorem independent (hx : 0 < x) (e : Resolution hm N x u) :
    d.hamiltonian = e.hamiltonian := by
  apply le_antisymm <;> apply LinearPMap.le_of_le_graph
  · rintro ⟨v,y⟩
    rw [d.graph_iff hx,e.graph_iff hx]
    exact id
  rintro ⟨v,y⟩
  rw [d.graph_iff hx,e.graph_iff hx]
  exact id

end KSVacuum.Physical.FixedBox.Resolution
