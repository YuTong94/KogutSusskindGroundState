import KSVacuum.GradientComparison

/-!
# Integrating the two form comparisons

The interior identification uses the conjugated density. A separate
representation of the exterior is sufficient and may use a different
measure, for instance product Haar measure on physical configurations.
-/

noncomputable section
open Real MeasureTheory
namespace KSVacuum.Well
open Hodge

variable {N m : ℕ} {hn : 0 < N} {hm : 1 < m} {s C d Z Q W : ℝ}

inductive Side where
  | physical
  | gaussian

def Side.choose : Side → ℝ → ℝ → ℝ
  | .physical, a, _ => a
  | .gaussian, _, b => b

structure InteriorIntegral (hm : 1 < m) (hn : 0 < N) (s d Z Q W : ℝ) where
  Ω : Type
  [meas : MeasurableSpace Ω]
  μ : Measure Ω
  E : Type
  [group : NormedAddCommGroup E]
  sample : Ω → Interior hm hn s d E
  norm : HasIntegralReal μ (fun z => (sample z).r^2) Z
  physical : HasIntegralReal μ (fun z => (sample z).physical) Q
  gaussian : HasIntegralReal μ (fun z => (sample z).gaussian) W

theorem InteriorIntegral.compare (h : InteriorIntegral hm hn s d Z Q W) (hm' : 36 ≤ m)
    (hs : 0 < s) (hC : 30000 ≤ C) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hd₀ : delta C N s ≤ d) (hk : 0 ≤ 1-4*d) :
    (1-4*d)*W ≤ Q + 4*d*Z ∧ (1-4*d)*Q ≤ W + 4*d*Z := by
  let := h.meas
  let := h.group
  have e z := abs_le.mp ((h.sample z).error hm' hs hC hd hd' hd₀)
  constructor
  · refine (h.gaussian.mul _).mono (h.physical.add (h.norm.mul _)) fun z => ?_
    linarith only [(e z).1]
  · refine (h.physical.mul _).mono (h.gaussian.add (h.norm.mul _)) fun z => ?_
    have k := (h.sample z).nonneg
    linarith only [mul_le_mul_of_nonneg_left (e z).2 hk,
      mul_nonneg (sq_nonneg d) k,mul_nonneg (sq_nonneg d) (sq_nonneg (h.sample z).r)]

inductive ExteriorValue (hm : 1 < m) (hn : 0 < N) (s : ℝ) : Side → ℝ → Prop where
  | physical {U A : Links} (h : Coordinate hn U A) (hu : Unitary U) (hp : Periodic N U)
      (he : s^2 ≤ totalMass N A) : ExteriorValue hm hn s .physical (P hm N s U)
  | gaussian {A : Links} (hp : Periodic N A) (ho : Orthogonal N A)
      (he : s^2 ≤ totalMass N A) : ExteriorValue hm hn s .gaussian (G hm N s A)

variable {j : Side}

theorem ExteriorValue.lower {V : ℝ} (h : ExteriorValue hm hn s j V) (hm' : 36 ≤ m)
    (hs : 0 < s) : barrier N s ≤ V := by
  cases h with
  | physical h hu hp he => exact outside_P hm hm' hs h hu hp he
  | gaussian hp ho he => exact outside_G hm hn hs hp ho he

structure ExteriorIntegral (hm : 1 < m) (hn : 0 < N) (s : ℝ) (j : Side) (Z Q : ℝ) where
  Ω : Type
  [meas : MeasurableSpace Ω]
  μ : Measure Ω
  K : Ω → ℝ
  V : Ω → ℝ
  n : Ω → ℝ
  outside : ∀ z, ExteriorValue hm hn s j (V z)
  positive : ∀ z, 0 ≤ K z ∧ 0 ≤ n z
  norm : HasIntegralReal μ n Z
  energy : HasIntegralReal μ (fun z => K z + V z * n z) Q

theorem ExteriorIntegral.lower (h : ExteriorIntegral hm hn s j Z Q) (hm' : 36 ≤ m)
    (hs : 0 < s) : barrier N s * Z ≤ Q := by
  let := h.meas
  refine (h.norm.mul _).mono h.energy fun z => ?_
  exact le_add_of_nonneg_of_le (h.positive z).1
    (mul_le_mul_of_nonneg_right ((h.outside z).lower hm' hs) (h.positive z).2)

end KSVacuum.Well
