import KSVacuum.VarianceBounds

/-!
# A dimension-free numerical multiplier in the logarithmic error bound
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

variable {I : Type} [Fintype I] {z t D R : ℝ} {x : I → ℝ}
  {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U : ℕ → (I → ℝ) → ℝ} {i : I}

theorem combine {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a+b| ≤ A+B :=
  (abs_add_le _ _).trans (add_le_add ha hb)

theorem Price.remainder_bound (q : Price U D) (h : Data p U)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (x : I → ℝ) : |remainder U z t x| ≤ 164*D := by
  have b := q.order_pair h ht x
  have p3 := (combine (combine (combine (b 0 3 (by decide) (by decide) (by decide))
      (b 1 2 (by decide) (by decide) (by decide)))
      (b 2 1 (by decide) (by decide) (by decide)))
      (b 3 0 (by decide) (by decide) (by decide)))
  have p4 := scaled hz 1 (combine (combine (b 1 3 (by decide) (by decide) (by decide))
      (b 2 2 (by decide) (by decide) (by decide)))
      (b 3 1 (by decide) (by decide) (by decide)))
  have p5 := scaled hz 2 (combine (b 2 3 (by decide) (by decide) (by decide))
      (b 3 2 (by decide) (by decide) (by decide)))
  have p6 := scaled hz 3 (b 3 3 (by decide) (by decide) (by decide))
  exact (abs_sub _ _).trans ((add_le_add (combine (combine (combine p3 p4) p5) p6)
    (q.order_trace h ht x)).trans_eq (by ring))

theorem Price.error (q : Price U D) (h : Data p U)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (x : I → ℝ) : |residual U z t x| ≤ 82*D*z^4 := by
  rw [h.factor,abs_mul,abs_of_nonneg (by positivity : 0 ≤ z^4/2)]
  exact (mul_le_mul_of_nonneg_left (q.remainder_bound h hz ht x)
    (by positivity : 0 ≤ z^4/2)).trans_eq (by ring)

end KSVacuum.Perturbed.Variance
