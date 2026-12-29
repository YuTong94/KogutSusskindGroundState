import KSVacuum.VarianceResidual

/-!
# A linear bound for the residual using only finitely many contractions
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

variable {I : Type} [Fintype I] {z t D R : ℝ} {x : I → ℝ}
  {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U : ℕ → (I → ℝ) → ℝ} {i : I}

theorem scaled {u : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (h : |u| ≤ D) :
    |t^n*u| ≤ D := by
  rw [abs_mul,abs_pow,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg u) (pow_le_one₀ ht.1 ht.2)).trans h

omit [Fintype I] in
theorem cubic_bound (ht : t ∈ Set.Icc (0:ℝ) 1) (h : ∀ n ≤ 3, |U n x| ≤ D) :
    |cubic t U x| ≤ 4*D := by
  have b := scaled ht 1 (h 1 (by decide))
  rw [pow_one] at b
  unfold cubic
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) (scaled ht 3 (h 3 (by decide)))).trans
  linarith only [abs_add_le (U 0 x) (t*U 1 x),h 0 (by decide),b,scaled ht 2 (h 2 (by decide))]

structure Price (U : Fields I) (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  trace : ∀ a ≤ 3, ∀ x, |lap (layer U 3 a) x| ≤ D
  pair : ∀ i ≤ 3, ∀ j ≤ 3, 3 ≤ i+j → ∀ a ≤ 3, ∀ b ≤ 3, ∀ x,
    |join (layer U i a) (layer U j b) x| ≤ D

theorem Price.order_trace (q : Price U D) (h : Data p U) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (x : I → ℝ) : |lap (order U t 3) x| ≤ 4*D := by
  rw [order,(h.layers 3).lap_cubic]
  exact cubic_bound ht fun a ha => q.trace a ha x

theorem Price.order_pair (q : Price U D) (h : Data p U) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (x : I → ℝ) (i j : ℕ) (hi : i ≤ 3) (hj : j ≤ 3) (e : 3 ≤ i+j) :
    |join (order U t i) (order U t j) x| ≤ 4*(4*D) := by
  rw [order,order,(h.layers i).join_cubic (h.layers j)]
  exact cubic_bound ht fun a ha => cubic_bound ht fun b hb => q.pair i hi j hj e a ha b hb x

end KSVacuum.Perturbed.Variance
