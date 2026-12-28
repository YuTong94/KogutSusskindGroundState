import KSVacuum.FiberOffset

/-!
# The constant correction preserves the physical integral

Half the retained action allowance is reserved for the error in the
normalizing constants. This is an additive constant on the whole chart.
-/

noncomputable section
open MeasureTheory Real
open scoped Quaternion
namespace KSVacuum.Weak
open Haar Oscillator
open CircleLog (Rotation stack)

variable {N m L M n k : ℕ} {hm : 1 < m} {hn : 0 < N} {hl : 0 < L}
  {δ x A B C α a b r D z₀ I Y : ℝ} {p : ChartScale m} {q : Threshold}
  {R₀ : Plan L M}
open Coordinates

structure HalfWords (p : ChartScale m) (r x : ℝ) (S F : ℝ) where
  γ : Type
  t : Terms γ
  length : t.M ≤ p.C*R x^p.k
  bounded : t.bounded (p.d x)
  residual : |S - t.eval (angularLog ∘ word)/r| ≤ p.remainder x/2
  linear : F = t.eval List.sum/r

def HalfWords.shift {S F w : ℝ} (h : HalfWords p r x S F)
    (hw : |w| ≤ p.remainder x/2) : WordData p r x (p.d x) (S+w) F where
  γ := h.γ
  t := h.t
  length := h.length
  bounded := h.bounded
  residual := by
    rw [add_sub_right_comm]
    exact (abs_add_le _ _).trans ((add_le_add h.residual hw).trans_eq (add_halves _))
  linear := h.linear

theorem constant_shift (w : ℝ)
    (V : GroupQ → Set (Coordinates.Space hl (Fin n)))
    (S : GroupQ → Coordinates.Space hl (Fin n) → ℝ) :
    exp (C+w) * average (fun g => restricted (V g)
      (chartAction hl R₀ α δ x (fun z => S g z + w))) =
    exp C * average (fun g => restricted (V g) (chartAction hl R₀ α δ x (S g))) := by
  have e (g : GroupQ) (z : Coordinates.Space hl (Fin n)) :
      restricted (V g) (chartAction hl R₀ α δ x (fun y => S g y + w)) z =
        exp (-w) * restricted (V g) (chartAction hl R₀ α δ x (S g)) z := by
    by_cases h : z ∈ V g
    · rw [restricted,restricted,Set.indicator_of_mem h,Set.indicator_of_mem h,
        density,density,← exp_add,chartAction,chartAction]
      congr 1
      ring
    simp [restricted,h]
  unfold average
  simp_rw [e,integral_const_mul]
  rw [← mul_assoc,← exp_add,add_neg_cancel_right]

end KSVacuum.Weak
