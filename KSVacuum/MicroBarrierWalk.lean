import KSVacuum.MicroBarrierOrder
import KSVacuum.MicroHeatWalkLimit

/-!
# Integration of the convergent mesh against a fixed continuous terminal profile
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
open Quadrature.Hopf

variable {I : Type}

def balls (A : LinkField I) (R : ℝ) : Set (LinkField I) :=
  Set.univ.pi fun i => region (A i) R

theorem balls_iff {A B : LinkField I} {R : ℝ} :
    B ∈ balls A R ↔ ∀ i, geodesic (A i) (B i) < R := by
  simp only [balls,Set.mem_pi,Set.mem_univ,forall_true_left,region,Set.mem_ofPred_eq]

theorem balls_mono {A : LinkField I} {R S : ℝ} (h : R ≤ S) : balls A R ⊆ balls A S :=
  fun _ q => balls_iff.mpr fun i => (balls_iff.mp q i).trans_le h

theorem balls_measurable [Fintype I] (A : LinkField I) (R : ℝ) : MeasurableSet (balls A R) :=
  MeasurableSet.univ_pi fun _ => region_measurable _ _

variable {N M : ℕ} [NeZero N] [NeZero M]

abbrev Slice (N M : ℕ) := LinkField (SpatialEdge N M)

variable {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (small : 36*(a*s) ≤ 1)
include ha hs small

theorem walk_continuous (n : ℕ) :
    Continuous (Function.uncurry (walkKernel a s (@spatialPotential N M _ _) n)) := by
  have p (Z : Slice N M) := (spatialPotential_range Z).1
  have h := funext fun X => funext fun Y =>
    walk_steps ha hs spatialPotential_continuous p (by linarith only [small]) n X Y
  rw [h]
  exact stopped_continuous
    (magnetic_continuous ha (bridgeStep_pos hs n) spatialPotential_continuous) _ _

theorem walk_integral (B : Slice N M) (D : Set (Slice N M)) {f : Slice N M → ℝ}
    (c : Continuous f) :
    Tendsto (fun n : ℕ => act D (walkKernel a s spatialPotential (2^n-1)) f B)
      atTop (𝓝 (act D (kernelLimit a s spatialPotential) f B)) := by
  have g := field_left (free_continuous (mul_pos ha hs)) B
  unfold act
  refine tendsto_integral_of_dominated_convergence
    (fun Y => freeDensity (a*s) B Y * |f Y|) ?_ (int_compact (g.mul c.abs)) ?_ ?_
  · intro n
    exact ((field_left (walk_continuous ha hs small (2^n-1)) B).mul c).aestronglyMeasurable
  · intro n
    filter_upwards with Y
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (walkKernel_nonneg ha hs small _ B Y _)]
    exact mul_le_mul_of_nonneg_right
      (walkKernel_free ha hs small _ B Y spatialPotential_continuous
        (fun Z => (spatialPotential_range Z).1)) (abs_nonneg _)
  exact Eventually.of_forall fun Y => (walk_converges ha hs small B Y).mul_const (f Y)

theorem killed_regular (R : ℝ) (n : ℕ) (A B : Slice N M) :
    Continuous (killedWalk a s R n A B) ∧ ∀ Y, 0 ≤ killedWalk a s R n A B Y := by
  have k := magnetic_submarkov ha (bridgeStep_pos hs n)
    (@spatialPotential_continuous N M _ _) (fun Z => (spatialPotential_range Z).1)
    ((mul_le_mul_of_nonneg_left (bridgeStep_le hs n) ha.le).trans
      (by linarith only [small] : a*s ≤ 1))
  rw [funext (killed_steps ha hs (by linarith only [small]) R n A B)]
  exact ⟨field_left (stopped_continuous k.cont _ _) B,k.stopped _ _ B⟩

end Barrier

end KSVacuum.Physical.PW.Micro
