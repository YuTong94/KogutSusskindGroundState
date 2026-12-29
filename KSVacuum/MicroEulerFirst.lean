import KSVacuum.MicroEulerEndpointDerivative
import KSVacuum.MicroEulerSmooth

/-!
# First variation with simultaneous change of time weight and endpoint
-/

noncomputable section
open Filter Topology Metric
open scoped unitInterval Classical ContDiff NNReal
namespace KSVacuum.Physical.MicroEuler

open scoped Quaternion RealInnerProductSpace
open PW.Micro
variable {N M : ℕ} [NeZero N] [NeZero M]
open MeasureTheory Finset

variable {A B C : RealField N M} {p w v : RealPath N M} {z : SpeedField N M}
  {m r : ℝ}

omit [NeZero N] [NeZero M] in
theorem uniform_continuous : Continuous (uniform N M) :=
  continuous_pi fun _ => continuous_id

theorem Near.support (h : Near r A B (uniform N M m)) (u : Short r) (a : 0 ≤ m)
    {n : ℝ} (k : Near r A C (uniform N M n)) :
    endpointTerm (tangent r A B (uniform N M m) 1) B C +
      (n-m)*potentialAt r A (C,n) ≤ cost r n A C - cost r m A B := by
  have s := h.endpoint u a (k.competitor u)
  have e := action_affine n m (trajectory r A C (uniform N M n))
    (tangent r A C (uniform N M n))
  change cost r n A C - _ = (n-m)*potentialAt r A (C,n) at e
  rw [← e]
  linarith only [s]

variable {U : ℝ → RealField N M} {b : ℝ → ℝ} {t q : ℝ}
  (h : Near r A (U t) (uniform N M (b t))) (f : HasDerivAt U C t)
  (g : HasDerivAt b q t) (e : ∀ᶠ x in 𝓝 t, ∀ i, ‖U x i‖ = 1)
include h f g e

theorem Near.eventually :
    ∀ᶠ x in 𝓝 t, Near r A (U x) (uniform N M (b x)) := by
  have c : ContinuousAt (fun x => ‖embedL‖ * ‖U x - A‖) t :=
    continuousAt_const.mul (f.continuousAt.sub continuousAt_const).norm
  have d : ContinuousAt (fun x => ‖uniform N M (b x)‖) t :=
    ((uniform_continuous (N := N) (M := M)).continuousAt.comp g.continuousAt).norm
  filter_upwards [e,c.eventually (gt_mem_nhds h.close),d.eventually (gt_mem_nhds h.weight)]
    with x hx hy hz
  exact ⟨h.small,h.first,hx,hy,hz⟩

theorem Near.first_variation (u : Short r) (a : 0 ≤ b t) :
    HasDerivAt (fun x => cost r (b x) A (U x))
      (momentum (tangent r A (U t) (uniform N M (b t)) 1) C +
        q*potentialAt r A (U t,b t)) t := by
  let w := tangent r A (U t) (uniform N M (b t)) 1
  have y : DifferentiableAt ℝ (fun x => (U x,b x)) t :=
    f.differentiableAt.prodMk g.differentiableAt
  have a₁ := (h.cost_smooth.differentiableAt (by simp)).comp t y
  have a₂ := (h.potential_smooth.differentiableAt (by simp)).comp t y
  exact supporting_deriv (E := fun x => cost r (b x) A (U x))
    (H := fun x => potentialAt r A (U x,b x))
    a₁ (endpointTerm_deriv f w)
    (endpointTerm_self ..) g a₂
    ((h.eventually f g e).mono fun _ k => h.support u a k)

end KSVacuum.Physical.MicroEuler
