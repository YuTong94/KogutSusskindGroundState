import KSVacuum.PhysicalPinnedAdjoint
import KSVacuum.PhysicalPinnedPair

/-!
# The self-adjoint pinned Hamiltonian on physical L²
-/

noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace ComplexConjugate LinearPMap
namespace KSVacuum.Physical.FixedBox.Resolution

open UniformGap (Domain Space includeState)
variable {m N : ℕ} [NeZero N] {x u : ℝ} {hm : 1 < m} (d : Resolution hm N x u)

scoped instance complete : CompleteSpace (Space N) := (invariant_closed _).completeSpace_coe

/-- The complete list of physical modes defines an unbounded operator. -/
def hamiltonian : Space N →ₗ.[ℂ] Space N := EnergyBasis.operator d.basis d.S.level

theorem dense : Dense (d.hamiltonian.domain : Set (Space N)) :=
  EnergyBasis.dense _ _

theorem selfAdjoint : IsSelfAdjoint d.hamiltonian := EnergyBasis.selfAdjoint _ _

theorem closed : d.hamiltonian.IsClosed := EnergyBasis.closed _ _

theorem eigenmode (i : ℕ) :
    (d.basis i,(d.S.level i : ℂ) • d.basis i) ∈ d.hamiltonian.graph :=
  EnergyBasis.mode _ _ _

theorem coefficients (v y : Space N) : (v,y) ∈ d.hamiltonian.graph ↔
    ∀ i, ⟪d.basis i,y⟫_ℂ = (d.S.level i : ℂ) * ⟪d.basis i,v⟫_ℂ :=
  EnergyBasis.graph_iff _ _

/-- Equality on all form tests, including tests outside the operator domain. -/
theorem form_tests (w : Domain N) (y : Space N) :
    (includeState w,y) ∈ d.hamiltonian.graph ↔
    ∀ a : Domain N, pair hm x u a w = ⟪includeState a,y⟫_ℂ := by
  rw [d.coefficients]
  constructor
  · intro h a
    apply (d.paired a w).unique
    apply (d.basis.hasSum_inner_mul_inner (includeState a) y).congr_fun
    intro i
    rw [h i,d.basis_eq,mul_left_comm]
    rfl
  intro h i
  rw [d.basis_eq,← h,← pair_flip,d.equation,map_mul,Complex.conj_ofReal,inner_conj_symm]
  rfl

end KSVacuum.Physical.FixedBox.Resolution
