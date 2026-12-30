import KSVacuum.PhysicalPinnedOperator

/-!
# Self-adjointness including equality of the two unbounded domains
-/

noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace ComplexConjugate LinearPMap
namespace KSVacuum.Physical.EnergyBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (b : HilbertBasis ℕ ℂ E) (levels : ℕ → ℝ)

theorem graph_left {v w : E} : (v,w) ∈ (operator b levels).graph ↔
    ∀ i, ⟪w,b i⟫_ℂ = (levels i : ℂ) * ⟪v,b i⟫_ℂ := by
  rw [graph_iff]
  constructor <;> intro h i <;>
    simpa only [inner_conj_symm,map_mul,Complex.conj_ofReal] using congrArg conj (h i)

theorem symmetric : (operator b levels).IsFormalAdjoint (operator b levels) := by
  intro x y
  have h := (graph_left b levels).mp ((operator b levels).mem_graph x)
  have k := (graph_iff b levels).mp ((operator b levels).mem_graph y)
  rw [← b.tsum_inner_mul_inner,← b.tsum_inner_mul_inner (x:E) ((operator b levels) y)]
  refine tsum_congr fun i => ?_
  rw [h i,k i]
  ring

variable [CompleteSpace E]

theorem maximal : (operator b levels)† ≤ operator b levels := by
  apply LinearPMap.le_of_le_graph
  intro p hp
  obtain ⟨y,rfl⟩ := (LinearPMap.mem_graph_iff' _).mp hp
  apply (graph_left b levels).mpr
  intro i
  obtain ⟨x,h,g⟩ := (LinearPMap.mem_graph_iff _).mp (mode b levels i)
  have a := LinearPMap.adjoint_isFormalAdjoint (dense b levels) y x
  change (x:E) = b i at h
  change operator b levels x = (levels i : ℂ) • b i at g
  rwa [h,g,inner_smul_right] at a

theorem selfAdjoint : IsSelfAdjoint (operator b levels) := by
  rw [LinearPMap.isSelfAdjoint_def]
  exact le_antisymm (maximal b levels) ((symmetric b levels).le_adjoint (dense b levels))

theorem closed : (operator b levels).IsClosed := (selfAdjoint b levels).isClosed

end KSVacuum.Physical.EnergyBasis
