import KSVacuum.MicroHeatTranspose
import KSVacuum.MicroHeatSurvival

/-!
# Exact comparison between equal subdivisions and dyadic convolution powers
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

variable {I : Type} [Fintype I] {V : LinkField I → ℝ} {a s : ℝ}
  (ha : 0 < a) (hs : 0 < s) (v : Continuous V) (p : ∀ Z, 0 ≤ V Z)
  (u : a*s ≤ 1)
include ha hs

include v in
theorem dyadic_power (n : ℕ) :
    dyadicKernel a V n s =
      stepped Set.univ (magneticStep a (s/(2:ℝ)^n) V) (2^n-1) := by
  induction n generalizing s with
  | zero =>
    rw [dyadic_zero,pow_zero,pow_zero,div_one,tsub_self,stepped]
  | succ n ih =>
    have z : 0 < (2:ℕ)^n := by positivity
    have h : 0 < s/2/(2:ℝ)^n := by positivity
    have t : (2:ℕ)^(n+1)-1 = (2^n-1)+(2^n-1)+1 := by rw [pow_succ]; omega
    rw [dyadic_succ,ih (half_pos hs),← stepped_join (magnetic_continuous ha h v),t,
      div_div,pow_succ,mul_comm (2:ℝ) ((2:ℝ)^n)]

include v p u in
theorem walk_steps (n : ℕ) (P Q : LinkField I) :
    walkKernel a s V n P Q =
      stepped Set.univ (magneticStep a (bridgeStep s n) V) (n+n+1) P Q := by
  have e := transposed_steps ha hs v p u MeasurableSet.univ n P Q
  rw [observedFields,Set.pi_univ,Set.preimage_univ,Measure.restrict_univ] at e
  exact e

include v p u in
theorem walk_dyadic (n : ℕ) (P Q : LinkField I) :
    walkKernel a s V (2^n-1) P Q = dyadicKernel a V (n+1) s P Q := by
  have z : 0 < (2:ℕ)^n := by positivity
  have b : bridgeStep s (2^n-1) = s / (2:ℝ)^(n+1) := by
    rw [bridgeStep,Nat.cast_sub z,Nat.cast_one,sub_add_cancel,Nat.cast_pow,
      Nat.cast_ofNat,pow_succ']
  have m : (2:ℕ)^(n+1)-1 = (2^n-1)+(2^n-1)+1 := by rw [pow_succ]; omega
  rw [walk_steps ha hs v p u,dyadic_power ha hs v,m,b]

variable {N M : ℕ} [NeZero N] [NeZero M]

include u in
theorem killed_steps (R : ℝ) (n : ℕ) (A P Q : SpatialEdge N M → GroupQ) :
    killedWalk a s R n A P Q =
      stepped (Set.univ.pi fun i => region (A i) R)
        (magneticStep a (bridgeStep s n) spatialPotential) (n+n+1) P Q := by
  let D := Set.univ.pi fun i => region (A i) R
  have h : MeasurableSet D := MeasurableSet.univ_pi fun _ => region_measurable _ _
  have e : observedFields D (n+n+1) = allInside A R (n+n+1) := by
    ext Z
    simp only [observedFields,Set.mem_preimage,D,Set.mem_pi,Set.mem_univ,
      forall_true_left,allInside,stays]
    exact forall_comm
  have d := transposed_steps ha hs spatialPotential_continuous
    (fun X => (spatialPotential_range X).1) u h n P Q
  rw [e] at d
  exact d

end KSVacuum.Physical.PW.Micro
