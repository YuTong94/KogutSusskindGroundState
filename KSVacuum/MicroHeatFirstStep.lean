import KSVacuum.MicroHeatTensor
import KSVacuum.MicroHeatKick

/-!
# Lower generator estimate for the symmetric magnetic subdivision
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open scoped unitInterval

variable {J A : Type} [Fintype J] [PseudoMetricSpace A] [CompactSpace A]
  {a ε : ℝ} {V : LinkField J → ℝ} {D : Set (LinkField J)}
  {F : A → LinkField J → ℝ} {G : J → A → LinkField J → ℝ}
  (ha : 0 < a) (v : Continuous V) (c : Continuous (Function.uncurry F))
include ha v c

theorem kick_expansion (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u X,
      |(∫ Y, freeDensity (a*t) X Y * kick a t V (F u) X Y ∂lawField J) -
        -(V X/a)*F u X| ≤ ε := by
  have r : Continuous (fun z : (A × LinkField J) × I × LinkField J =>
      kick a z.2.1 V (F z.1.1) z.1.2 z.2.2) :=
    (magneticSlope_continuous (continuous_subtypeVal.comp continuous_snd.fst)
      (((v.comp continuous_fst.snd).add (v.comp continuous_snd.snd)).neg.div_const _)).mul
      (c.comp (continuous_fst.fst.prodMk continuous_snd.snd))
  filter_upwards [free_variable (F := fun t u => kick a t V (F u)) r ha hε] with t ht
  intro u X
  rw [← kick_zero]
  exact ht u X

/-- Free updates are made one link at a time. The two magnetic terms contribute one
copy of the potential, by continuity alone. -/
theorem magnetic_lower (h : ∀ e, Supports D e F (G e)) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u X, X ∈ D →
      F u X + t * (a/2 * (∑ e, lapAt e (G e u) X) - V X/a * F u X - ε) ≤
        ∫ Y, magneticStep a t V X Y * F u Y ∂lawField J := by
  have d : 0 < ε/(2*a) := by positivity
  filter_upwards [(positive_scale ha).eventually (free_lower h d),
    kick_expansion ha v c (half_pos hε),self_mem_nhdsWithin] with t f k ht
  intro u X hx
  have cf : Continuous (F u) := c.comp (show Continuous
    (fun Z : LinkField J => (u,Z)) from continuous_const.prodMk continuous_id)
  rw [kick_action ha ht v cf]
  have e : a * (ε/(2*a)) = ε/2 := by field_simp
  linarith only [f u X hx,mul_le_mul_of_nonneg_left (abs_le.mp (k u X)).1
    (show 0 ≤ t from le_of_lt ht),congrArg (fun z => t*z) e]

end KSVacuum.Physical.PW.Micro
