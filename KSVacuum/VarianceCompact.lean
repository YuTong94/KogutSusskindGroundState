import KSVacuum.VarianceEstimate

/-!
# Finiteness at a fixed volume and independent control of the residual price
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

variable {I : Type} [Fintype I] {z t D R : ℝ} {x : I → ℝ}
  {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U : ℕ → (I → ℝ) → ℝ} {i : I}

theorem finite_bound {J : Type} [Fintype J] (v : CompactRange p)
    {F : J → (I → ℝ) → ℝ} (h : ∀ j, Regular p (F j)) :
    ∃ B, 0 ≤ B ∧ ∀ j x, |F j x| ≤ B := by
  choose b a c using fun j => (h j).bounded v
  exact ⟨∑ j, b j,sum_nonneg fun j _ => a j,fun j x =>
    (c j x).trans (single_le_sum (f := b) (fun i _ => a i) (mem_univ j))⟩

theorem Data.price (h : Data p U) (v : CompactRange p) : ∃ D, Price U D := by
  obtain ⟨M,hm,m⟩ := finite_bound v (F := fun a : Fin 4 => lap (layer U 3 a))
    fun a => ((h.layers 3) a).laplacian
  let Y := fun q : (Fin 4 × Fin 4) => layer U q.1 q.2
  have u (q : Fin 4 × Fin 4) : Regular p (Y q) := h.layers q.1 q.2
  obtain ⟨N,_,n⟩ := finite_bound v
    (F := fun q : (Fin 4 × Fin 4) × Fin 4 × Fin 4 => join (Y q.1) (Y q.2))
    fun q => (u q.1).pair (u q.2)
  refine ⟨max M N,hm.trans (le_max_left _ _),?_,?_⟩
  · exact fun a ha x => (m ⟨a,by omega⟩ x).trans (le_max_left _ _)
  intro i hi j hj _ a ha b hb x
  exact (n ((⟨i,by omega⟩,⟨a,by omega⟩),⟨j,by omega⟩,⟨b,by omega⟩) x).trans
    (le_max_right _ _)

theorem Data.cubic_bound_all (h : Data p U) (v : CompactRange p) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x, |cubic t U x| ≤ M := by
  obtain ⟨B,hb,b⟩ := finite_bound v (F := fun i : Fin 4 => U i) fun i => h i
  exact ⟨4*B,by positivity,fun _ ht x => cubic_bound ht fun i hi => b ⟨i,by omega⟩ x⟩

end KSVacuum.Perturbed.Variance
