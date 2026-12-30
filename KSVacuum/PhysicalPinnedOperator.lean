import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The maximal operator of an ordered Hilbert basis expansion
-/

noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace ComplexConjugate LinearPMap
namespace KSVacuum.Physical.EnergyBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (b : HilbertBasis ℕ ℂ E) (levels : ℕ → ℝ)

/-- A vector lies in the operator domain exactly when its weighted
coordinates represent a Hilbert-space vector. -/
def weighted : Submodule ℂ (E × E) where
  carrier := {p | ∀ i, ⟪b i,p.2⟫_ℂ = (levels i : ℂ) * ⟪b i,p.1⟫_ℂ}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro x y hx hy i
    simp only [Prod.snd_add,Prod.fst_add,inner_add_right,hx i,hy i,mul_add]
  smul_mem' := by
    intro z x hx i
    change ⟪b i,z • x.2⟫_ℂ = (levels i : ℂ) * ⟪b i,z • x.1⟫_ℂ
    rw [inner_smul_right,inner_smul_right,hx i]
    exact mul_left_comm _ _ _

def operator : E →ₗ.[ℂ] E := (weighted b levels).toLinearPMap

theorem determined {v w : E} (h : ∀ i, ⟪b i,v⟫_ℂ = ⟪b i,w⟫_ℂ) : v = w := by
  apply b.repr.injective
  apply lp.ext
  funext i
  exact (b.repr_apply_apply v i).trans ((h i).trans (b.repr_apply_apply w i).symm)

theorem graph_eq : (operator b levels).graph = weighted b levels := by
  apply Submodule.toLinearPMap_graph_eq
  intro p hp e
  apply determined b
  intro i
  rw [hp i,e,inner_zero_right,mul_zero]

theorem graph_iff {v w : E} : (v,w) ∈ (operator b levels).graph ↔
    ∀ i, ⟪b i,w⟫_ℂ = (levels i : ℂ) * ⟪b i,v⟫_ℂ := by
  rw [graph_eq]
  rfl

theorem mode (i : ℕ) : (b i,(levels i : ℂ) • b i) ∈ (operator b levels).graph := by
  rw [graph_iff]
  intro j
  rw [inner_smul_right]
  by_cases q : j = i
  · rw [q]
  rw [b.orthonormal.inner_eq_zero q,mul_zero,mul_zero]

theorem dense : Dense ((operator b levels).domain : Set E) := by
  intro v
  apply mem_closure_of_tendsto (b.hasSum_repr v)
  exact Eventually.of_forall fun s => Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem _ _ (LinearPMap.mem_domain_of_mem_graph (mode b levels i)))

end KSVacuum.Physical.EnergyBasis
