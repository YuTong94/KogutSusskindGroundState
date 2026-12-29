import KSVacuum.RegularUpperHolderCompressed
import KSVacuum.RegularUpperHolderEqual

/-!
# Unequal-width chessboard inequality including the unmarked gaps
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Matrix Schatten
namespace MicroSlice

variable {Ω : Type} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ] (m L : ℕ) [NeZero m] [NeZero L]
  {J : ℕ} [NeZero J] (S : Finset (ZMod J)) {p : ℝ}
  {A K : Ω → Ω → ℝ} {F : ZMod J → Ω → Ω → ℝ}

theorem unequal_continuous (g : ((2*m:ℕ):ℝ) ≤ p)
    (balance : (S.card:ℝ)/p + ((J-S.card:ℕ):ℝ)/L = 1)
    (h : Continuous (Function.uncurry A)) (k : Kernel K)
    (s : ∀ i ∈ S, F i = A ∨ F i = Function.swap A) (r : ∀ i ∉ S, F i = K) :
    cycle μ J F ≤ repeated μ m A ^ ((S.card:ℝ)/((2*m:ℕ):ℝ)) *
      cycle μ L (fun _ => K) ^ (((J-S.card:ℕ):ℝ)/L) := by
  have c (i : ZMod J) : Continuous (Function.uncurry (F i)) := by
    by_cases e : i ∈ S
    · rcases s i e with d|d
      · rw [d]
        exact h
      rw [d]
      exact h.comp continuous_swap
    rw [r i e]
    exact k.continuous
  refine le_of_tendsto_of_tendsto (trace_tendsto μ c)
    ((count_tendsto (repeated_tendsto μ m h) S.card (Nat.cast_pos.mpr (NeZero.pos (2*m)))).mul
      (count_tendsto (power_tendsto μ L k) (J-S.card) (Nat.cast_pos.mpr (NeZero.pos L)))) ?_
  refine Eventually.of_forall fun n => compressed_trace m L S g balance
    (atom_gram μ (planeApprox Ω n) k) (F := fun i => atomMatrix μ (planeApprox Ω n) (F i))
    (A := atomMatrix μ (planeApprox Ω n) A) ?_ ?_
  · intro i e
    rcases s i e with d|d
    · exact Or.inl (congrArg (atomMatrix μ _) d)
    exact Or.inr ((congrArg (atomMatrix μ _) d).trans (atom_flip _ _ _))
  exact fun i e => congrArg (atomMatrix μ _) (r i e)

theorem unequal_cycle (u : 1 < J) (S : Finset (ZMod J)) (g : ((2*m:ℕ):ℝ) ≤ p)
    (balance : (S.card:ℝ)/p + ((J-S.card:ℕ):ℝ)/L = 1)
    (h : Mark A) (k : Kernel K)
    (s : ∀ i ∈ S, F i = A ∨ F i = Function.swap A) (r : ∀ i ∉ S, F i = K) :
    cycle μ J F ≤ repeated μ m A ^ ((S.card:ℝ)/((2*m:ℕ):ℝ)) *
      cycle μ L (fun _ => K) ^ (1 - (S.card:ℝ)/p) := by
  obtain ⟨G,d⟩ := h.approximate μ
  have b (i : ZMod J) : ∃ H : ℕ → Ω → Ω → ℝ, Approximation μ (F i) H ∧
      (∀ n, i ∈ S → H n = G n ∨ H n = Function.swap (G n)) ∧
      (∀ n, i ∉ S → H n = K) := by
    by_cases e : i ∈ S
    · rcases s i e with w|w
      · rw [w]
        exact ⟨G,d,fun _ _ => Or.inl rfl,fun _ y => (y e).elim⟩
      rw [w]
      exact ⟨_,d.flip,fun _ _ => Or.inr rfl,fun _ y => (y e).elim⟩
    rw [r i e]
    obtain ⟨C,x⟩ := k.mark.bounded
    refine ⟨fun _ => K,⟨fun _ => k.continuous,⟨C,?_⟩,
      Eventually.of_forall fun _ => tendsto_const_nhds⟩,
      fun _ y => (e y).elim,fun _ _ => rfl⟩
    intro _ y z
    rw [Real.norm_eq_abs,abs_of_nonneg (k.nonneg _ _)]
    exact x y z
  choose H a b₁ b₂ using b
  rw [show 1-(S.card:ℝ)/p = ((J-S.card:ℕ):ℝ)/L by linarith]
  refine le_of_tendsto_of_tendsto
    (cycle_tendsto μ u (G := fun n i => H i n) a)
    ((count_tendsto (d.repeated m) S.card (Nat.cast_pos.mpr (NeZero.pos (2*m)))).mul tendsto_const_nhds) ?_
  exact Eventually.of_forall fun n => unequal_continuous μ m L S g balance
    (d.continuous n) k (F := fun i => H i n) (fun i => b₁ i n) (fun i => b₂ i n)

end MicroSlice

end KSVacuum.Haar.Forest.Rect.Mesh
