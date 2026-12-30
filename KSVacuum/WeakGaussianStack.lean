import KSVacuum.WeakGaussianReduction
import KSVacuum.FiberLedger

/-!
# Iterating the reduction over different quotient dimensions
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open CircleLog
variable {α M a b A x : ℝ} {n k : ℕ}
  {X : ℕ → Type} [∀ i, MeasureSpace (X i)] [∀ i, SFinite (volume : Measure (X i))]

theorem descend (data : ℕ → Layer α M a b) (O : ℕ → Rotation (Fin 3))
    (E : ∀ i, X i → ℝ)
    (r : ∀ i < n, Nonempty (Reduction (data i) k (O i) (E (i+1)) (E i))) :
    mass (E n) = stack (range n) data k O * mass (E 0) := by
  induction n with
  | zero => simp [stack]
  | succ n ih =>
    obtain ⟨q⟩ := r n (Nat.lt_succ_self _)
    rw [q.integral, ih (fun i h => r i (Nat.lt_succ_of_lt h)),
      stack,stack,prod_range_succ,mul_comm _ ((data n).factor k (O n)),mul_assoc]

theorem conversion (u : Conversion α M a b A x) (s : u.steps = range n)
    (O : ℕ → Rotation (Fin 3)) (E : ∀ i, X i → ℝ)
    (r : ∀ i < n, Nonempty (Reduction (u.data i) k (O i) (E (i+1)) (E i))) :
    mass (E n) = u.factor k O * mass (E 0) := by
  rw [Conversion.factor,s]
  exact descend u.data O E r

end KSVacuum.Weak.Gaussian
