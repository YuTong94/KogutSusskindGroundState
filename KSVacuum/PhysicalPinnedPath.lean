import KSVacuum.PhysicalPinnedOperatorGap
import KSVacuum.PhysicalPinnedGap
import KSVacuum.WeakGaussianAll

/-!
# The two segments of the physical operator path
-/

noncomputable section
open Filter Topology
open scoped InnerProductSpace LinearPMap
namespace KSVacuum.Physical.FixedBox

open UniformGap (Domain Space includeState)
open scoped Resolution
variable {m N : ℕ} [NeZero N] {x u γ : ℝ} {hm : 1 < m}

/-- Both legs have a common spectral gap for the self-adjoint operators
represented by the physical forms. All points have the same lower bound
on the radius of isolation of their simple ground energy. -/
theorem theorem_one_operator :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, ∃ hm : 1 < 2^j, 36 ≤ 2^j ∧
      ∀ X : ℝ, 0 < X → ∃ γ : ℝ, 0 < γ ∧
        ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
          (∀ x ∈ Set.Ioc (0:ℝ) X, OperatorGap hm N x 1 γ) ∧
          (∀ u ∈ Set.Icc (0:ℝ) 1, OperatorGap hm N X u γ) := by
  obtain ⟨j₀,h⟩ := theorem_one
  refine ⟨j₀,fun j hj => ?_⟩
  obtain ⟨hm,q,k⟩ := h j hj
  refine ⟨hm,q,fun X hX => ?_⟩
  obtain ⟨γ,p,b⟩ := k X hX
  refine ⟨γ,p,?_⟩
  intro N _ n e
  obtain ⟨a,t⟩ := b N n e
  exact ⟨fun x hx => operator_gap n hx.1 zero_le_one p (a x hx),
    fun u hu => operator_gap n hX hu.1 p (t u hu)⟩

/-- In the weak box the isolation radius can be taken to be log(2)/41
uniformly, without choosing a lower cutoff on the positive coupling. -/
theorem weak_operator :
    ∀ᶠ m : ℕ in atTop, 36 ≤ m ∧ ∀ hm : 1 < m,
      ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ < 1 ∧ ∀ x ∈ Set.Ioc (0:ℝ) x₀,
        ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N → OperatorGap hm N x 1 (Real.log 2 / 41) := by
  filter_upwards [eventual_floor] with m g
  refine ⟨g.1,?_⟩
  intro hm
  obtain ⟨x₀,p,s,t,u⟩ := g.2 hm
  refine ⟨x₀,p,s,?_⟩
  intro x hx N _ n e
  exact operator_gap n hx.1 zero_le_one (lt_trans (by norm_num : (0:ℝ) < 1/60) t)
    ((u x hx).2 N n e)

end KSVacuum.Physical.FixedBox
