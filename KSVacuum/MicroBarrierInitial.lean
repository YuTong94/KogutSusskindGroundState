import KSVacuum.MicroBarrierWalk
import KSVacuum.MicroBarrierTransport
import KSVacuum.MicroHeatWeak

/-!
# Local hypotheses for a shrinking WKB unit mass
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
open Quadrature.Hopf
variable {I : Type} [Fintype I]

theorem balls_open (A : LinkField I) (R : ℝ) : IsOpen (balls A R) :=
  isOpen_set_pi Set.finite_univ fun i _ =>
    isOpen_lt (continuous_first geodesic_continuous (A i)) continuous_const

theorem balls_nhds (A : LinkField I) {R : ℝ} (h : 0 < R) : balls A R ∈ 𝓝 A :=
  (balls_open A R).mem_nhds (balls_iff.mpr fun i => by rw [geodesic_self]; exact h)

/-- A density relative to the exact free kernel, locally bounded, with relative
value tending to one at the diagonal. No limit away from the diagonal is needed. -/
structure Initial (a R : ℝ) (A : LinkField I) (P : Profile I) : Prop where
  regular : ∀ᶠ t in 𝓝[>] (0:ℝ), Continuous (P t)
  local_density : ∃ (F : Profile I) (B : ℝ),
    Tendsto (Function.uncurry F) (𝓝[>] 0 ×ˢ 𝓝 A) (𝓝 1) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ Y ∈ balls A R,
      |F t Y| ≤ B ∧ freeDensity (a*t) A Y * F t Y = P t Y

variable {a R : ℝ} {A : LinkField I} {P : Profile I} (h : Initial a R A P)
include h

theorem Initial.shrink {r : ℝ} (hr : r ≤ R) : Initial a r A P := by
  obtain ⟨F,B,c,d⟩ := h.local_density
  refine ⟨h.regular,F,B,c,?_⟩
  filter_upwards [d] with t ht Y hy using ht Y (balls_mono hr hy)

theorem Initial.against (ha : 0 < a) (hr : 0 < R)
    {g : Profile I} (cg : Continuous (Function.uncurry g)) {L : ℝ}
    (b : ∀ s Y, |g s Y| ≤ L) :
    Tendsto (fun t => ∫ Y in balls A R, g t Y * P t Y ∂lawField I)
      (𝓝[>] 0) (𝓝 (g 0 A)) := by
  obtain ⟨F,B,c,d⟩ := h.local_density
  let D := balls A R
  let f := fun t : ℝ => D.indicator (fun Y => F t Y * g t Y)
  have m : Tendsto (Function.uncurry f) (𝓝[>] 0 ×ˢ 𝓝 A) (𝓝 (g 0 A)) := by
    have q : Tendsto (Function.uncurry g) (𝓝[>] 0 ×ˢ 𝓝 A) (𝓝 (g 0 A)) :=
      (cg.tendsto (0,A)).comp
        ((tendsto_fst.mono_right nhdsWithin_le_nhds).prodMk_nhds tendsto_snd)
    rw [← one_mul (g 0 A)]
    apply (c.mul q).congr'
    filter_upwards [prod_mem_prod (univ_mem (f := 𝓝[>] (0:ℝ))) (balls_nhds A hr)]
      with x hx
    exact (Set.indicator_of_mem hx.2 (fun Y => F x.1 Y * g x.1 Y)).symm
  have w : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ Y, |f t Y| ≤ |B| * |L| := by
    filter_upwards [d] with t ht Y
    by_cases x : Y ∈ balls A R
    · rw [show f t Y = _ from Set.indicator_of_mem x (fun Y => F t Y * g t Y),abs_mul]
      exact mul_le_mul ((ht Y x).1.trans (le_abs_self _))
        ((b t Y).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)
    rw [show f t Y = 0 from Set.indicator_of_notMem x _,abs_zero]
    positivity
  have e : ∀ᶠ t in 𝓝[>] (0:ℝ),
      (fun Y => freeDensity (a*t) A Y * f t Y) = D.indicator (fun Y => g t Y * P t Y) := by
    filter_upwards [d] with t ht
    funext Y
    by_cases x : Y ∈ D
    · rw [show f t Y = _ from Set.indicator_of_mem x (fun Y => F t Y * g t Y),
        Set.indicator_of_mem x,← mul_assoc,(ht Y x).2,mul_comm]
    rw [show f t Y = 0 from Set.indicator_of_notMem x _,Set.indicator_of_notMem x,mul_zero]
  have i : ∀ᶠ t in 𝓝[>] (0:ℝ),
      Integrable (fun Y => freeDensity (a*t) A Y * f t Y) (lawField I) := by
    filter_upwards [e,h.regular] with t ht hp
    rw [ht]
    have u : Continuous (g t) :=
      cg.comp (show Continuous (fun Y : LinkField I => (t,Y)) from
        continuous_const.prodMk continuous_id)
    exact (int_compact (u.mul hp)).indicator (balls_measurable A R)
  refine (free_concentrates.weighted ha m w i).congr' ?_
  filter_upwards [e] with t ht
  rw [ht,integral_indicator (balls_measurable A R)]

end Barrier

end KSVacuum.Physical.PW.Micro
