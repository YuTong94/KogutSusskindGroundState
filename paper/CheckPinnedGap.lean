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

/-- The degree-ten Bernstein polynomial in the manuscript agrees with
the smoothing even at both endpoints of its transition interval. -/
example (t : ℝ) (lo : 9/20 ≤ t) (hi : t ≤ 11/20) :
    let v := 10*t - 9/2
    Smoothing.profile.denom t = 1/2 + 1/10 *
      ∑ j ∈ Finset.range 11, (Nat.choose 10 j : ℝ) * v^j *
        (1-v)^(10-j) * max (j/10-1/2 : ℝ) 0 :=
  FixedBox.Fundamental.smoothing_middle lo hi

open FixedBox.Fundamental (matrixLaw coordinates magneticSum)

/-- The potential in the coefficient test multiplies by the plaquette
sum and the two smoothed winding penalties. The latter use the explicit
tent weights on both coordinates, including on unequal blocks. -/
example {m N : ℕ} [NeZero N] (hm : 1 < m) (x u : ℝ) (v : Hilbert N) :
    ∀ᵐ V ∂matrixLaw N, coordinates N (multiplier (NeZero.pos N) hm x u v) V =
      (((2*(N:ℝ)^2 * magneticSum V + u * FixedBox.Spatial.windingPin hm V)/x : ℝ) : ℂ) *
        coordinates N v V :=
  FixedBox.Spatial.action_ae hm x u v

open PW.Micro.Evolution (coeff)

/-- Product modes, including modes outside the gauge-invariant sector,
test the exact operator. Each spin is half its natural number label. -/
example {m N : ℕ} [NeZero N] {hm : 1 < m} {x u : ℝ}
    (d : FixedBox.Resolution hm N x u) (hx : 0 < x) (v y : Space N) :
    (v,y) ∈ d.hamiltonian.graph ↔ ∀ n (i : Tensor.Multi N n),
      coeff i y.val = (x:ℂ)/2 *
        (((∑ e, ((PW.profile i e : ℝ)/2) * ((PW.profile i e : ℝ)/2 + 1) : ℝ) : ℂ) *
          coeff i v.val) +
        coeff i (multiplier (NeZero.pos N) hm x u v.val) := by
  rw [FixedBox.Casimir.coefficient_equation d hx]
  simp only [FixedBox.Casimir.spin_energy]

/-- The physical finite-spin matrices characterize the unbounded graph
by convergence on each projected input. -/
example {m N : ℕ} [NeZero N] {hm : 1 < m} {x u : ℝ}
    (d : FixedBox.Resolution hm N x u) (hx : 0 < x) (v y : Space N) :
    (v,y) ∈ d.hamiltonian.graph ↔
      Tendsto (FixedBox.Casimir.finiteOutput hm x u v) atTop (nhds y) :=
  FixedBox.Casimir.graph_limit d hx v y

/-- The first and second moments distinguish form and operator domains.
Cutoffs increase on every link at once. -/
example {m N : ℕ} [NeZero N] {hm : 1 < m} {x u : ℝ}
    (d : FixedBox.Resolution hm N x u) (hx : 0 < x) (v : Space N) :
    (v.val ∈ domain (NeZero.pos N) .physical ↔
      ∃ C : ℝ, ∀ n, (∑ i : Tensor.Multi N n, PW.energy i * ‖coeff i v.val‖^2) ≤ C) ∧
    (v ∈ d.hamiltonian.domain ↔
      ∃ C : ℝ, ∀ n, (∑ i : Tensor.Multi N n, (PW.energy i)^2 * ‖coeff i v.val‖^2) ≤ C) :=
  ⟨FixedBox.Casimir.form_domain v,FixedBox.Casimir.operator_moment d hx v⟩

/-- The same gap is the distance from the vacuum energy to the rest
of the complex spectrum of the unbounded physical operator. -/
example {m N : ℕ} [NeZero N] {hm : 1 < m} {x u : ℝ}
    (d : FixedBox.Resolution hm N x u) (h : 0 < spacing hm N x u) :
    Metric.infDist (FixedBox.E₀ hm N x u : ℂ)
      (d.hamiltonian.resolventSetᶜ \ {(FixedBox.E₀ hm N x u : ℂ)}) = spacing hm N x u :=
  d.spectral_distance (sub_pos.mp h)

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
#print axioms FixedBox.Casimir.realization
#print axioms FixedBox.Casimir.common_domain
#print axioms FixedBox.Casimir.spin_energy
#print axioms FixedBox.Fundamental.smoothing_middle
#print axioms FixedBox.Casimir.form_domain
#print axioms FixedBox.Casimir.operator_moment
#print axioms FixedBox.Resolution.spectral_distance
#print axioms FixedBox.Spatial.action_ae
#print axioms FixedBox.Spatial.plan_step
#print axioms FixedBox.Spatial.plan_small
#print axioms FixedBox.Fundamental.matrix_theorem_one
#print axioms FixedBox.Fundamental.matrix_theorem_one_infima
#print axioms FixedBox.Fundamental.matrix_basis
#print axioms FixedBox.Fundamental.rotate_matrix
