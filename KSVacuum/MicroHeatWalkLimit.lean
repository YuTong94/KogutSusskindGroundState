import KSVacuum.MicroHeatMesh
import KSVacuum.MicroHeatSpatialLimit

/-!
# Convergence of the magnetic bridge products and the killed comparison
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Function (uncurry)
variable {I : Type} [Fintype I] {V : LinkField I → ℝ} {a s K : ℝ}
  (ha : 0 < a) (hs : 0 < s) (small : 36*(a*s) ≤ 1)
  (v : Continuous V) (p : ∀ Z, 0 ≤ V Z)
  (lip : ∀ P Q, |V P - V Q| ≤ K * displacement P Q)
include ha hs small

include v p lip in
theorem walk_uniform :
    TendstoUniformly (fun n : ℕ => uncurry (walkKernel a s V (2^n-1)))
      (uncurry (kernelLimit a s V)) atTop := by
  intro U hU
  have h := (tendsto_add_atTop_nat 1).eventually ((dyadic_limit ha hs small v p lip) U hU)
  filter_upwards [h] with n hn X
  change (kernelLimit a s V X.1 X.2,walkKernel a s V (2^n-1) X.1 X.2) ∈ U
  rw [walk_dyadic ha hs v p (by linarith only [small])]
  exact hn X

variable {N M : ℕ} [NeZero N] [NeZero M]

theorem walk_converges (P Q : SpatialEdge N M → GroupQ) :
    Tendsto (fun n : ℕ => walkKernel a s spatialPotential (2^n-1) P Q) atTop
      (𝓝 (kernelLimit a s spatialPotential P Q)) :=
  (walk_uniform ha hs small spatialPotential_continuous
    (fun Z => (spatialPotential_range Z).1) spatial_lipschitz).tendsto_at (P,Q)

theorem killed_compare {c R : ℝ} (w : s ≤ c) (r : 64*c ≤ R) (cost : exitCost a c R ≤ 1)
    (A P Q : SpatialEdge N M → GroupQ)
    (e : ∀ i, geodesic (A i) (P i) ≤ R/64) (f : ∀ i, geodesic (A i) (Q i) ≤ R/64)
    {L : ℝ} (h : Tendsto (fun n : ℕ => killedWalk a s R (2^n-1) A P Q) atTop (𝓝 L)) :
    (1 - exitCost a c R) ^ Fintype.card (SpatialEdge N M) *
        kernelLimit a s spatialPotential P Q ≤ L ∧
      L ≤ kernelLimit a s spatialPotential P Q := by
  have b := walk_converges ha hs small P Q
  exact ⟨le_of_tendsto_of_tendsto (b.const_mul _) h
    (Eventually.of_forall fun n => walk_survival ha hs small w r cost _ A P Q e f),
    le_of_tendsto_of_tendsto h b (Eventually.of_forall fun n =>
      killedWalk_upper ha hs small (2^n-1) A P Q)⟩

end KSVacuum.Physical.PW.Micro
