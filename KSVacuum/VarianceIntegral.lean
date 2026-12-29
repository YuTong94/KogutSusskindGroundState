import KSVacuum.VariancePairing

/-!
# Linearity and integrability under scaling of the Gaussian test function
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

variable {I : Type} [Fintype I] {z t D R : ℝ} {x : I → ℝ}
  {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U : ℕ → (I → ℝ) → ℝ} {i : I}

def Valid (z : ℝ) (f : (I → ℝ) → ℝ) := Integrable (fun x => f x * density z x)

theorem Valid.scale (a : Valid z f) (s : ℝ) : Valid z (fun x => s*f x) := by
  unfold Valid
  simp_rw [mul_assoc]
  exact a.const_mul s

theorem integral_scale (z : ℝ) (f : (I → ℝ) → ℝ) (s : ℝ) :
    integral z (fun x => s*f x) = s*integral z f := by
  unfold integral
  simp_rw [mul_assoc,integral_const_mul]

theorem Valid.sum {A : I → (I → ℝ) → ℝ} (a : ∀ i, Valid z (A i)) :
    Valid z (fun x => ∑ i, A i x) := by
  unfold Valid
  simp_rw [sum_mul]
  exact integrable_finsetSum _ fun i _ => a i

theorem integral_sum {A : I → (I → ℝ) → ℝ} (a : ∀ i, Valid z (A i)) :
    integral z (fun x => ∑ i, A i x) = ∑ i, integral z (A i) := by
  unfold integral
  simp_rw [sum_mul]
  exact integral_finsetSum _ fun i _ => a i

theorem integral_add' (a : Valid z f) (b : Valid z g) :
    integral z (fun x => f x + g x) = integral z f + integral z g := by
  unfold integral
  simp_rw [add_mul]
  exact integral_add a b

theorem Regular.sample (h : Regular p f) (v : CompactRange p) (hz : 0 < z)
    (s : ℝ) : Valid z (fun x => f (s • x)) := by
  obtain ⟨_,_,b⟩ := h.bounded v
  exact bounded_int hz (h.smooth.continuous.comp (show Continuous (fun x : I → ℝ => s • x) by fun_prop))
    fun x => b (s • x)

theorem Regular.mixed (h : Regular p f) (v : CompactRange p) (hz : 0 < z)
    (hu : z ≤ 1) (s : ℝ) (i : I) : Valid z (fun x => x i * f (s • x)) := by
  obtain ⟨_,_,b⟩ := h.bounded v
  exact product_int hz hu i (h.smooth.continuous.comp (show Continuous (fun x : I → ℝ => s • x) by fun_prop))
    fun x => b (s • x)

theorem Regular.gaussian (h : Regular p f) (v : CompactRange p) (hz : 0 < z)
    (hu : z ≤ 1) (s : ℝ) (i : I) :
    integral z (fun x => x i * f (s • x)) =
      z * (s * integral z (fun x => grad i f (s • x))) := by
  obtain ⟨_,_,b⟩ := h.bounded v
  obtain ⟨D,_,c⟩ := (h.derivative i).bounded v
  rw [← integral_scale]
  apply plain_parts hz hu (h.sampled_direction i s)
  · exact h.smooth.continuous.comp (show Continuous (fun x : I → ℝ => s • x) by fun_prop)
  · exact continuous_const.mul
      ((h.derivative i).smooth.continuous.comp (show Continuous (fun x : I → ℝ => s • x) by fun_prop))
  · exact fun x => b (s • x)
  · exact fun x => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (c _) (abs_nonneg s))

end KSVacuum.Perturbed.Variance
