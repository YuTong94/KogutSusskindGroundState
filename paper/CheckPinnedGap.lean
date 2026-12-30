import KSVacuum.PhysicalPinnedPath
import KSVacuum.WeakMaxwellMatrixEndpoint
import KSVacuum.WeakMaxwellMatrixBasis
import KSVacuum.WeakMaxwellMatrixAxes

/-!
# A reader's check of the two spectral bounds in Theorem 1 of KS_vacuum

Run this file from the project root after building the library. The energy
is in inverse side-length units. The first leg holds the pin at full strength
while x ranges over (0,X]. The second holds x at X and reduces u from 1 to 0.
-/

noncomputable section
open KSVacuum KSVacuum.Physical MeasureTheory Filter
open scoped InnerProductSpace

namespace PinnedGapCheck

example (N : ℕ) [NeZero N] (v : Hilbert N) :
    v ∈ domain (NeZero.pos N) .physical ↔
      (∀ i : Generator N, DifferentiableAt ℝ
        (fun t => flow (NeZero.pos N) i t v) 0) ∧
      ∀ g : Gauge N, pull (NeZero.pos N) g v = v :=
  Iff.rfl

/-- Equations (1) and (2). Both windings use the same spatial plan
and the same smoothing profile. All expectations use product Haar law. -/
def Q {m : ℕ} (hm : 1 < m) (N : ℕ) [NeZero N] (x u : ℝ)
    (v : UniformGap.Domain N) : ℝ :=
  x/2 * (∑ i : Generator N, ‖deriv (fun t => flow (NeZero.pos N) i t v.val) 0‖^2) +
  2*(N:ℝ)^2/x * (∫ U : Config N,
    (∑ p : Sites N, (2 - 2 * (plaquette (field (NeZero.pos N) U) (liftSite p)).re)) *
      ‖v.val U‖^2 ∂law N) +
  u/x * (∫ U : Config N,
    let H := (Plan.manuscript m hm N).2.period Smoothing.profile (field (NeZero.pos N) U)
    2 * (‖H Axis.x - 1‖^2 + ‖H Axis.y - 1‖^2) * ‖v.val U‖^2 ∂law N)

example {m N : ℕ} [NeZero N] (hm : 1 < m) (x u : ℝ) :
    Q hm N x u = FixedBox.family hm N x u :=
  rfl

/-- The second variational level counts multiplicity. -/
def spacing {m : ℕ} (hm : 1 < m) (N : ℕ) [NeZero N] (x u : ℝ) : ℝ :=
  sSup {c : ℝ | ∃ w : UniformGap.Domain N, ∀ v : UniformGap.Domain N,
    ⟪w,v⟫_ℂ = 0 → c * ‖v‖^2 ≤ Q hm N x u v} -
  sSup {c : ℝ | ∀ v : UniformGap.Domain N, c * ‖v‖^2 ≤ Q hm N x u v}

/-- The manuscript theorem applies to the expanded form by definitional
equality. The pitch is fixed before X and the bound is uniform in N. -/
example :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, ∃ hm : 1 < 2^j, 36 ≤ 2^j ∧
      ∀ X : ℝ, 0 < X → ∃ γ : ℝ, 0 < γ ∧
        ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
          (∀ x ∈ Set.Ioc (0:ℝ) X, γ ≤ spacing hm N x 1) ∧
          (∀ u ∈ Set.Icc (0:ℝ) 1, γ ≤ spacing hm N X u) :=
  FixedBox.theorem_one

/-- Along either leg the variational gap equals the difference of the
first two ordered energies in a complete physical Hilbert basis. -/
example {m N : ℕ} [NeZero N] (hm : 1 < m) (hN : 4 ≤ N) {x u : ℝ}
    (hx : 0 < x) (hu : 0 ≤ u) :
    ∃ d : FixedBox.Resolution hm N x u,
      (∀ i, d.basis i = UniformGap.includeState (d.modes.v i)) ∧
      spacing hm N x u = d.S.level 1 - d.S.level 0 := by
  obtain ⟨d⟩ := FixedBox.resolution hm (by omega : 2 ≤ N) hx hu
  exact ⟨d,d.basis_eq,congrArg₂ (· - ·) d.lowest.2 d.lowest.1⟩

/-- The weak-box threshold can be chosen before the lattice size.
This bound holds for all sufficiently large integer pitches. -/
example :
    ∀ᶠ m : ℕ in atTop, 36 ≤ m ∧ ∀ hm : 1 < m,
      ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ < 1 ∧ 1/60 < Real.log 2 / 41 ∧
        ∀ x ∈ Set.Ioc (0:ℝ) x₀, Real.log 2 / 41 ≤ sInf (pinned hm x) ∧
          ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
            Real.log 2 / 41 ≤ spacing hm N x 1 :=
  Physical.eventual_floor

open UniformGap (Space Domain includeState)
open scoped FixedBox.Resolution

/-- The operator has exactly the graph specified by the weak form. The
complement of its resolvent set consists of the listed levels. -/
example {m N : ℕ} [NeZero N] {hm : 1 < m} {x u : ℝ} (hx : 0 < x)
    (d : FixedBox.Resolution hm N x u) :
    IsSelfAdjoint d.hamiltonian ∧
    (∀ v y : Space N, (v,y) ∈ d.hamiltonian.graph ↔
      ∃ w : Domain N, includeState w = v ∧
        ∀ a : Domain N, pair hm x u a w = ⟪includeState a,y⟫_ℂ) ∧
    d.hamiltonian.resolventSetᶜ = Set.range (fun i => (d.S.level i : ℂ)) :=
  ⟨d.selfAdjoint,d.graph_iff hx,d.spectrum⟩

/-- The same energy spacing in fundamental SU(2) matrix coordinates. -/
example {m N : ℕ} [NeZero N] (hm : 1 < m) (x u : ℝ) :
    Variational.gap (FixedBox.Fundamental.matrixEnergy hm N x u) = spacing hm N x u := by
  rw [Variational.gap,FixedBox.Fundamental.matrix_first,FixedBox.Fundamental.matrix_second]
  rfl

end PinnedGapCheck

#check FixedBox.theorem_one
#check FixedBox.theorem_one_infima
#print axioms FixedBox.theorem_one
#print axioms FixedBox.theorem_one_infima
#print axioms FixedBox.resolution
#print axioms FixedBox.Resolution.basis_eq
#print axioms Physical.eventual_floor
#print axioms Physical.eventual_gap
#print axioms FixedBox.theorem_one_operator
#print axioms FixedBox.Fundamental.matrix_theorem_one
#print axioms FixedBox.Fundamental.matrix_theorem_one_infima
#print axioms FixedBox.Fundamental.matrix_basis
#print axioms FixedBox.Fundamental.rotate_matrix
