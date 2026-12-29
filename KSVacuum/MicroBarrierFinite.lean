import KSVacuum.MicroBarrierWalk

/-!
# Two comparisons of the stopped terminal integral with free-endpoint integrals
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
open Quadrature.Hopf
variable {N M : ℕ} [NeZero N] [NeZero M] {a s c R : ℝ}
  (ha : 0 < a) (hs : 0 < s) (small : 36*(a*s) ≤ 1)
  {f P : Slice N M → ℝ} (cf : Continuous f) (cp : Continuous P)
  (p : ∀ Y, 0 ≤ P Y)

def stopped (a s R : ℝ) (n : ℕ) (A B : Slice N M) (f : Slice N M → ℝ) :=
  ∫ Y in balls A R, killedWalk a s R n A B Y * f Y ∂lawField (SpatialEdge N M)

include ha hs small cf cp p

theorem stopped_upper (n : ℕ) (A B : Slice N M) (b : ∀ Y ∈ balls A R, f Y ≤ P Y) :
    stopped a s R n A B f ≤ act (balls A R) (walkKernel a s spatialPotential n) P B := by
  obtain ⟨h,z⟩ := killed_regular ha hs small R n A B
  have k : Integrable (fun Y => killedWalk a s R n A B Y * f Y)
      (lawField (SpatialEdge N M)) := int_compact (h.mul cf)
  apply integral_mono_ae k.integrableOn
    (act_integrable (walk_continuous ha hs small n) cp (balls A R) B)
  filter_upwards [ae_restrict_mem (balls_measurable A R)] with Y hy
  exact (mul_le_mul_of_nonneg_left (b Y hy) (z Y)).trans
    (mul_le_mul_of_nonneg_right (killedWalk_upper ha hs small n A B Y) (p Y))

theorem stopped_lower (w : s ≤ c) (r : 64*c ≤ R) (cost : exitCost a c R ≤ 1)
    (n : ℕ) (A B : Slice N M) (e : ∀ i, geodesic (A i) (B i) ≤ R/64)
    (b : ∀ Y ∈ balls A R, f Y ≤ -P Y) :
    (1 - exitCost a c R) ^ Fintype.card (SpatialEdge N M) *
      act (balls A (R/64)) (walkKernel a s spatialPotential n) P B ≤
        -stopped a s R n A B f := by
  obtain ⟨h,z⟩ := killed_regular ha hs small R n A B
  let μ := lawField (SpatialEdge N M)
  have k : Integrable (fun Y => killedWalk a s R n A B Y * P Y) μ := int_compact (h.mul cp)
  have j : Integrable (fun Y => killedWalk a s R n A B Y * f Y) μ := int_compact (h.mul cf)
  have m : balls A (R/64) ⊆ balls A R := balls_mono (by linarith only [w,hs,r])
  have d := setIntegral_mono_set (s := balls A (R/64)) (t := balls A R) k.integrableOn
    (ae_of_all _ fun Y => mul_nonneg (z Y) (p Y)) (Eventually.of_forall m)
  refine le_trans ?_ (d.trans ?_)
  · rw [act,← integral_const_mul]
    apply integral_mono_ae
      ((act_integrable (walk_continuous ha hs small n) cp (balls A (R/64)) B).const_mul _)
      k.integrableOn
    filter_upwards [ae_restrict_mem (balls_measurable A (R/64))] with Y hy
    exact (mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right
      (walk_survival ha hs small w r cost n A B Y e (fun i => (balls_iff.mp hy i).le)) (p Y))
  rw [stopped,← integral_neg]
  apply integral_mono_ae k.integrableOn j.integrableOn.neg
  filter_upwards [ae_restrict_mem (balls_measurable A R)] with Y hy
  have u : P Y ≤ -f Y := by linarith only [b Y hy]
  exact (mul_le_mul_of_nonneg_left u (z Y)).trans_eq (mul_neg _ _)

end Barrier

end KSVacuum.Physical.PW.Micro
