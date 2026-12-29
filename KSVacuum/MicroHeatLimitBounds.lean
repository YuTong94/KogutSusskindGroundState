import KSVacuum.MicroHeatPositive

/-!
# Free comparison bounds for the continuous magnetic kernel
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

variable {I : Type} [Fintype I] {V : LinkField I → ℝ} {a s K B : ℝ}
  (ha : 0 < a) (hs : 0 < s) (small : 36*(a*s) ≤ 1)
  (v : Continuous V) (p : ∀ Z, 0 ≤ V Z)
  (lip : ∀ P Q, |V P - V Q| ≤ K * displacement P Q)
include ha hs small

include v p lip in
theorem kernel_bounds (b : ∀ Z, V Z ≤ B) (P Q : LinkField I) :
    exp (-(s/a)*B) * freeDensity (a*s) P Q ≤ kernelLimit a s V P Q ∧
    kernelLimit a s V P Q ≤ freeDensity (a*s) P Q := by
  have d : Tendsto (fun n => dyadicKernel a V n s P Q) atTop (𝓝 (kernelLimit a s V P Q)) :=
    (dyadic_limit ha hs small v p lip).tendsto_at (P,Q)
  have u : a*s ≤ 1 := by linarith only [small]
  exact ⟨ge_of_tendsto d (Eventually.of_forall fun n => dyadic_lower ha hs u v b n P Q),
    le_of_tendsto d (Eventually.of_forall fun n => (dyadic_range ha hs v p u n P Q).2)⟩

variable {N M : ℕ} [NeZero N] [NeZero M]

theorem spatial_bounds (P Q : SpatialEdge N M → GroupQ) :
    exp (-(s/a)*(8*(N:ℝ)*M)) * freeDensity (a*s) P Q ≤ kernelLimit a s spatialPotential P Q ∧
    kernelLimit a s spatialPotential P Q ≤ freeDensity (a*s) P Q :=
  kernel_bounds ha hs small spatialPotential_continuous (fun Z => (spatialPotential_range Z).1)
    spatial_lipschitz (fun Z => (spatialPotential_range Z).2) P Q

theorem spatial_positive (P Q : SpatialEdge N M → GroupQ) :
    0 < kernelLimit a s spatialPotential P Q :=
  (mul_pos (exp_pos _) (free_pos (mul_pos ha hs) (by linarith only [small]) P Q)).trans_le
    (spatial_bounds ha hs small P Q).1

end KSVacuum.Physical.PW.Micro
