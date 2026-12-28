import KSVacuum.TiltVariance
import Mathlib.Probability.ConditionalProbability

/-!
# Probability of the whole cube, including large dimension

Condition successively on the earlier coordinates. Bounds on linear
tilts and control of the mean are needed only under conditioning events
of positive probability. They imply positivity of the next event.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ProbabilityTheory
namespace KSVacuum.Cube
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def box (A : ℕ → Set Ω) (n : ℕ) := {ω | ∀ i < n, ω ∈ A i}

omit [MeasurableSpace Ω] in
theorem box_succ (A : ℕ → Set Ω) (n : ℕ) : box A (n+1) = box A n ∩ A n := by
  ext
  simp only [box,mem_ofPred_eq,mem_inter_iff,Nat.forall_lt_succ_right]

theorem exp_cost {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 1/2) : exp (-2*p) ≤ 1-p := by
  rw [neg_mul, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (2*p)) (by linarith : 0 ≤ 1-p)
  nlinarith

theorem product_cost {A : ℕ → Set Ω} {p : ℝ} (n : ℕ)
    (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (hm : ∀ i < n, MeasurableSet (A i))
    (h : ∀ i < n, μ (box A i) ≠ 0 → (μ[|box A i]).real (A i)ᶜ ≤ p) :
    exp (-2*p*n) ≤ μ.real (box A n) := by
  induction n with
  | zero =>
    have he : box A 0 = univ := by ext; simp [box]
    simp [he]
  | succ n ih =>
    have hl := ih (fun i hi => hm i (by omega)) (fun i hi => h i (by omega))
    have hn : μ (box A n) ≠ 0 := by
      intro hz
      have he := (exp_pos _).trans_le hl
      simp [Measure.real,hz] at he
    have := cond_isProbabilityMeasure hn
    have he := h n (by omega) hn
    rw [probReal_compl_eq_one_sub (hm n (by omega))] at he
    have hb : MeasurableSet (box A n) := by
      simp only [box, ofPred_forall]
      exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun hi => hm i (by omega)))
    rw [box_succ, Measure.real, ← cond_mul_eq_inter hb _ μ, ENNReal.toReal_mul,
      Nat.cast_succ, mul_add, mul_one, add_comm, exp_add]
    exact mul_le_mul ((exp_cost hp hp').trans (by change _ ≤ (μ[|box A n]).real (A n); linarith))
      hl (exp_pos _).le ENNReal.toReal_nonneg

def inside (X : ℕ → Ω → ℝ) (m : ℕ → ℝ) (u : ℝ) (i : ℕ) :=
  {ω | |X i ω - m i| ≤ u}

theorem cube_mass {a c r : ℝ} (ha : 0 < a) (hr : 0 < r) (hc : 0 < c)
    {X : ℕ → Ω → ℝ} {m : ℕ → ℝ} (n : ℕ)
    (hsmall : 2 * Scales.tail (c*a^2/8) r ≤ 1/2)
    (hX : ∀ i < n, Measurable (X i))
    (h : ∀ i < n, μ (box (inside X m (width a r)) i) ≠ 0 →
      ∃ z : ℝ, TiltBound (fun ω => X i ω - z) (μ[|box (inside X m (width a r)) i]) (r/c) ∧
        |z-m i| ≤ width a r/4) :
    exp (-4*n*Scales.tail (c*a^2/8) r) ≤ μ.real (box (inside X m (width a r)) n) := by
  rw [show -4*n*Scales.tail (c*a^2/8) r = -2*(2*Scales.tail (c*a^2/8) r)*n by ring]
  apply product_cost n (by unfold Scales.tail; positivity) hsmall
  · intro i hi
    exact measurableSet_le (continuous_abs.measurable.comp ((hX i hi).sub_const (m i))) measurable_const
  intro i hi hk
  have := cond_isProbabilityMeasure hk
  obtain ⟨z,hz,hz'⟩ := h i hi hk
  simpa [inside, compl_ofPred, not_le] using coordinate_tail ha hr hc hz hz'

end KSVacuum.Cube
