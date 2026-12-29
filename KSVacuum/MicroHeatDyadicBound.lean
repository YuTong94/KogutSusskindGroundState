import KSVacuum.MicroHeatConvolution

/-!
# Continuity and pointwise domination on every dyadic subdivision
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open Function (uncurry)

variable {I : Type} [Fintype I] {V : LinkField I → ℝ}
  {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (v : Continuous V)
include ha hs v

theorem magnetic_continuous : Continuous (uncurry (magneticStep a s V)) :=
  (((continuous_const (y := -(s/(2*a)))).mul (v.comp continuous_fst)).rexp.mul
    (free_continuous (mul_pos ha hs))).mul
      (((continuous_const (y := -(s/(2*a)))).mul (v.comp continuous_snd)).rexp)

theorem dyadic_continuous (n : ℕ) : Continuous (uncurry (dyadicKernel a V n s)) := by
  induction n generalizing s with
  | zero => exact magnetic_continuous ha hs v
  | succ n ih =>
    have d := ih (half_pos hs)
    exact field_continuous d d

variable (p : ∀ Z, 0 ≤ V Z) (u : a*s ≤ 1)
include p u

omit v in
theorem magnetic_range (P Q : LinkField I) :
    magneticStep a s V P Q ∈ Set.Icc 0 (freeDensity (a*s) P Q) := by
  have w (Z) : exp (-(s/(2*a)) * V Z) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (p Z))
  have d := free_pos (mul_pos ha hs) u P Q
  unfold magneticStep
  exact ⟨by positivity,(mul_le_of_le_one_right (by positivity) (w Q)).trans
    (mul_le_of_le_one_left d.le (w P))⟩

theorem dyadic_range (n : ℕ) (P Q : LinkField I) :
    dyadicKernel a V n s P Q ∈ Set.Icc 0 (freeDensity (a*s) P Q) := by
  induction n generalizing s P Q with
  | zero => exact magnetic_range ha hs p u P Q
  | succ n ih =>
    have t := half_pos hs
    have w := mul_pos ha t
    have k : a*(s/2) ≤ 1 := by linarith only [u]
    have r := ih t k
    have b := dyadic_continuous ha t v n
    have c := free_continuous (I := I) w
    rw [dyadic_succ]
    constructor
    · exact integral_nonneg fun z => mul_nonneg (r P z).1 (r z Q).1
    have e : a*(s/2)+a*(s/2) = a*s := by ring
    have m := integral_mono (field_integrable b b P Q) (field_integrable c c P Q)
      (fun z => mul_le_mul (r P z).2 (r z Q).2 (r z Q).1 (free_pos w k P z).le)
    refine m.trans_eq ?_
    change fieldChain (freeDensity _) (freeDensity _) P Q = _
    rw [freeChain w w,e]

end KSVacuum.Physical.PW.Micro
