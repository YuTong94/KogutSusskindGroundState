import KSVacuum.MicroHeatCompose

/-!
# The discrete killed kernel with an arbitrary number of interior observations
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Function (uncurry)

/-- The index records interior observation times. The endpoints are both free. -/
def skeleton (μ : Measure GroupQ) (K : LinkKernel) : ℕ → LinkKernel
  | 0 => K
  | n+1 => chain μ K (skeleton μ K n)

variable (μ : Measure GroupQ) [IsFiniteMeasure μ] {K : LinkKernel} (hK : Continuous (uncurry K))
include hK

theorem skeleton_continuous (n : ℕ) : Continuous (uncurry (skeleton μ K n)) := by
  induction n with
  | zero => exact hK
  | succ n ih => exact continuous_chain μ hK ih

theorem skeleton_join (m n : ℕ) :
    skeleton μ K (m+n+1) = chain μ (skeleton μ K m) (skeleton μ K n) := by
  induction m with
  | zero => rw [zero_add,skeleton,skeleton]
  | succ m ih =>
    rw [Nat.succ_add,skeleton,ih,show skeleton μ K (m+1) = chain μ K (skeleton μ K m) by rfl,
      chain_assoc μ μ hK (skeleton_continuous μ hK m) (skeleton_continuous μ hK n)]

theorem skeleton_symmetric (e : ∀ p q, K p q = K q p) (n : ℕ) (p q : GroupQ) :
    skeleton μ K n p q = skeleton μ K n q p := by
  induction n generalizing p q with
  | zero => exact e p q
  | succ n ih =>
    nth_rw 1 [skeleton]
    rw [show n+1 = n+0+1 by simp,skeleton_join μ hK n 0,show skeleton μ K 0 = K by rfl]
    unfold chain
    exact integral_congr_ae (ae_of_all _ fun z => by dsimp only; rw [e p z,ih z q,mul_comm])

omit hK [IsFiniteMeasure μ] in
theorem skeleton_nonneg (e : ∀ p q, 0 ≤ K p q) (n : ℕ) (p q : GroupQ) :
    0 ≤ skeleton μ K n p q := by
  induction n generalizing p q with
  | zero => exact e p q
  | succ n ih => exact integral_nonneg (fun z => mul_nonneg (e p z) (ih z q))

theorem skeleton_mass (n : ℕ) (p : GroupQ) :
    mass μ (skeleton μ K (n+1)) p = ∫ z, K p z * mass μ (skeleton μ K n) z ∂μ :=
  mass_chain μ μ hK (skeleton_continuous μ hK n) p

end KSVacuum.Physical.PW.Micro
