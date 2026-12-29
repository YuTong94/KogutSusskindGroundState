import KSVacuum.PhysicalUniformGap
import KSVacuum.PhysicalUniformComplete

/-!
# A reader's check of Theorem 1 of UniformGap

Run from the project root after building the library. The first two
examples expand the physical domain, the form and both variational
levels. The bound follows from the theorem by definitional equality.
The third example gives the same bound on the first two eigenvalues
in an ordered resolution with a complete basis of the physical space.
-/

open KSVacuum KSVacuum.Physical MeasureTheory
open scoped InnerProductSpace

example (N : ℕ) [NeZero N] (v : Hilbert N) :
    v ∈ domain (NeZero.pos N) .physical ↔
      (∀ i : Generator N, DifferentiableAt ℝ
        (fun t => flow (NeZero.pos N) i t v) 0) ∧
      ∀ g : Gauge N, pull (NeZero.pos N) g v = v :=
  Iff.rfl

example {x₀ X : ℝ} (h₀ : 0 < x₀) (hX : x₀ ≤ X) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
      ∀ x ∈ Set.Icc x₀ X,
        let Q := fun v : UniformGap.Domain N =>
          (∑ i : Generator N, ‖deriv (fun t => flow (NeZero.pos N) i t v.val) 0‖^2) / 2 +
          2 / (x / (N : ℝ))^2 * ∫ U : Config N,
            (∑ p : Sites N, (2 - 2 * (plaquette (field (NeZero.pos N) U) (liftSite p)).re)) *
              ‖v.val U‖^2 ∂law N
        γ ≤ sSup {c : ℝ | ∃ w : UniformGap.Domain N, ∀ v : UniformGap.Domain N,
                ⟪w,v⟫_ℂ = 0 → c * ‖v‖^2 ≤ Q v} -
            sSup {c : ℝ | ∀ v : UniformGap.Domain N, c * ‖v‖^2 ≤ Q v} :=
  UniformGap.theorem_one h₀ hX

example {x₀ X : ℝ} (h₀ : 0 < x₀) (hX : x₀ ≤ X) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
      ∀ x ∈ Set.Icc x₀ X, ∃ d : UniformGap.Resolution N x,
        (∀ i, d.basis i = UniformGap.includeState (d.modes.v i)) ∧
        γ ≤ d.S.level 1 - d.S.level 0 := by
  obtain ⟨γ,hγ,b⟩ := UniformGap.theorem_one h₀ hX
  refine ⟨γ,hγ,?_⟩
  intro N _ f e x hx
  obtain ⟨d⟩ := UniformGap.resolution (by omega : 2 ≤ N) (h₀.trans_le hx.1)
  refine ⟨d,d.basis_eq,?_⟩
  rw [← d.lowest.1,← d.lowest.2]
  exact b N f e x hx

#check UniformGap.theorem_one
#print axioms UniformGap.theorem_one
#print axioms UniformGap.fixed_volume
#print axioms UniformGap.resolution
#print axioms UniformGap.Resolution.basis_eq
