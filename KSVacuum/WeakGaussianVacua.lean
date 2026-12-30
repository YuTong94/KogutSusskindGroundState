import KSVacuum.WeakGaussianVacuum
import KSVacuum.WeakGaussianAll

/-!
# One quantitative vacuum-line estimate on both legs of the physical path
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical InnerProductSpace Quaternion
namespace KSVacuum.Physical.FixedBox

variable {m N : ℕ} [NeZero N] {x u : ℝ}

/-- The eigenvector may depend on the parameters. The bound for the
energy away from that vector is common to every lattice and both legs. -/
def VacuumPath (hm : 1 < m) : Prop :=
  ∀ X : ℝ, 0 < X → ∃ γ : ℝ, 0 < γ ∧
    ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
      (∀ x ∈ Set.Ioc (0:ℝ) X, Vacuum hm N x 1 γ) ∧
      (∀ u ∈ Set.Icc (0:ℝ) 1, Vacuum hm N X u γ)

theorem uniform_vacuum {hm : 1 < m} (h : CommonGap hm) : VacuumPath hm := by
  intro X hX
  obtain ⟨γ,p,b⟩ := h X hX
  refine ⟨γ,p,?_⟩
  intro N _ f e
  obtain ⟨a,t⟩ := b N f e
  exact ⟨fun x hx => vacuum_of_gap f hx.1 zero_le_one p (a x hx),
    fun u hu => vacuum_of_gap f hX hu.1 p (t u hu)⟩

theorem eventual_vacuum :
    ∀ᶠ m : ℕ in atTop, 36 ≤ m ∧ ∀ h : 1 < m, VacuumPath h := by
  filter_upwards [eventual_gap] with m g
  exact ⟨g.1,fun h => uniform_vacuum (g.2 h).2⟩

theorem dyadic_vacuum :
    ∀ᶠ j : ℕ in atTop, 36 ≤ 2^j ∧ ∀ h : 1 < 2^j, VacuumPath h := by
  filter_upwards [dyadic_gap] with j g
  exact ⟨g.1,fun h => uniform_vacuum (g.2 h).2⟩

/-- The explicit weak-box constant also works in the excess bound. -/
theorem weak_vacuum :
    ∀ᶠ m : ℕ in atTop, 36 ≤ m ∧ ∀ hm : 1 < m,
      ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ < 1 ∧ ∀ x ∈ Set.Ioc (0:ℝ) x₀,
        ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N → Vacuum hm N x 1 (log 2 / 41) := by
  filter_upwards [eventual_weak_box] with m g
  refine ⟨g.1,?_⟩
  intro hm
  obtain ⟨x₀,p,s,t,u⟩ := g.2 hm
  refine ⟨x₀,p,s,?_⟩
  intro x hx N _ n e
  exact vacuum_of_gap n hx.1 zero_le_one (lt_trans (by norm_num : (0:ℝ) < 1/60) t)
    ((u x hx).2 N n e)

end KSVacuum.Physical.FixedBox
