import KSVacuum.MicroHeatRefineWeight

/-!
# One-step dyadic error with a single enlarged free transition
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

variable {I : Type} [Fintype I]

def unitError (I : Type) [Fintype I] (a K s : ℝ) :=
  s/(4*a) * K * (2 * ((Fintype.card I:ℝ) * (8 * √(a*(s/2)))) * inflation I ^2)

theorem inflate_two {t : ℝ} (ht : 0 < t) (u : 36*t ≤ 1) (P Z Q : LinkField I) :
    (displacement P Z + displacement Z Q) * (freeDensity t P Z * freeDensity t Z Q) ≤
      2*((Fintype.card I:ℝ) * (8*√t)) * inflation I ^2 *
        (freeDensity (36*t) P Z * freeDensity (36*t) Z Q) := by
  have d := free_pos (I := I) ht (by linarith only [u])
  have w := free_pos (I := I) (by positivity : 0 < 36*t) u
  have a (X Y : LinkField I) : 0 ≤ inflation I * freeDensity (36*t) X Y :=
    mul_nonneg inflation_pos.le (w X Y).le
  have b (X Y U V : LinkField I) := mul_le_mul (inflate_moment ht u X Y)
    (inflate_plain ht u U V) (d U V).le (mul_nonneg (by positivity) (a X Y))
  linarith only [b P Z Z Q,b Z Q P Z]

variable {V : LinkField I → ℝ} {a s K : ℝ}
  (ha : 0 < a) (hs : 0 < s) (hK : 0 ≤ K)
include ha hs hK

theorem unitError_nonneg : 0 ≤ unitError I a K s := by
  unfold unitError
  positivity

theorem midpoint_error (u : 36*(a*s) ≤ 1)
    (p : ∀ Z, 0 ≤ V Z) (lip : ∀ P Q, |V P - V Q| ≤ K * displacement P Q)
    (P Z Q : LinkField I) :
    |magneticStep a (s/2) V P Z * magneticStep a (s/2) V Z Q -
      exp (stepArgument a s V P Q) * (freeDensity (a*(s/2)) P Z * freeDensity (a*(s/2)) Z Q)| ≤
    unitError I a K s * (freeDensity (36*(a*(s/2))) P Z * freeDensity (36*(a*(s/2))) Z Q) := by
  let t := a*(s/2)
  have e : 0 < t := by unfold t; positivity
  have w : 36*t ≤ 1 := by unfold t; linarith only [u]
  have d := free_pos (I := I) e (by linarith only [w])
  have g := mul_pos (d P Z) (d Z Q)
  rw [argument_form,argument_form,mul_mul_mul_comm,← exp_add,← sub_mul,abs_mul,
    abs_of_pos g]
  apply (mul_le_mul_of_nonneg_right (argument_loss ha hs p lip P Z Q) g.le).trans
  rw [mul_assoc _ (displacement P Z + displacement Z Q)]
  refine (mul_le_mul_of_nonneg_left (inflate_two e w P Z Q) (by positivity :
    0 ≤ s/(4*a)*K)).trans_eq ?_
  unfold unitError t
  ring

end KSVacuum.Physical.PW.Micro
