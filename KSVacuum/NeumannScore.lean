import KSVacuum.NeumannParametric
import KSVacuum.NeumannKernel

/-!
# The score of the actual pin marginal is a conditional mean force
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

variable (p : I → Prop) [DecidablePred p]

namespace Box
variable [Fintype I] (B : Box I) (U f : Fn I)

/-- Conditional expectation as a continuous function of the pin values. -/
def conditioned : Fn (Pins p) where
  toFun x := (B.rest p).avg (sectionFree p x U) (sectionFree p x f)
  continuous_toFun := by
    have z (x : Pins p → ℝ) : B.partialIntegral p (boltz U) x ≠ 0 :=
      ((B.rest p).Z_pos (sectionFree p x U)).ne'
    simp only [avg_apply, ← Z_W]
    exact (B.partialIntegral p (boltz U * f)).continuous.div
      (B.partialIntegral p (boltz U)).continuous z

def logDensity : Fn (Pins p) :=
  ⟨fun x => log (B.marginalDensity p U x), (B.marginalDensity p U).continuous.log
    (fun x => (B.marginal_pos p U x).ne')⟩

theorem logDensity_eq (x : Pins p → ℝ) : B.logDensity p U x =
    log ((B.rest p).Z (sectionFree p x U)) - log (B.Z U) := by
  change log (B.marginalDensity p U x) = _
  rw [B.marginal_value p, log_div ((B.rest p).Z_pos _).ne' (B.Z_pos _).ne']

variable [DecidableEq I]
omit [Fintype I] in
theorem pin_variation (i : Pins p) (d : Slope i.val U f) (x : Pins p → ℝ) :
    Variation (fun t => sectionFree p (Function.update x i t) U)
      (fun t => sectionFree p (Function.update x i t) f) := by
  have h : Continuous (fun z : ℝ × (Free p → ℝ) => join p (Function.update x i z.1) z.2) :=
    (continuous_join p).comp (((continuous_update (A := fun _ => ℝ) i).comp
      ((continuous_const (y := x)).prodMk continuous_fst)).prodMk continuous_snd)
  refine ⟨U.continuous.comp h, f.continuous.comp h, ?_⟩
  intro t y
  exact slope_pin p y i d x t

theorem score (P : Potential I) (r : ℝ) (i : Pins p) :
    Slope i (B.logDensity p (r⁻¹ • P.U))
      ((-r⁻¹) • B.conditioned p (r⁻¹ • P.U) (P.A i.val)) := by
  intro x t
  have e := pin_variation p _ _ i ((P.dU i.val).smul r⁻¹) x
  simp only [B.logDensity_eq p]
  convert (e.logZ (B.rest p) t).sub_const (log (B.Z (r⁻¹ • P.U))) using 1
  let z := Function.update x i t
  change -r⁻¹ * (B.rest p).avg (sectionFree p z (r⁻¹ • P.U)) (sectionFree p z (P.A i.val)) =
    -(B.rest p).avg (sectionFree p z (r⁻¹ • P.U)) (r⁻¹ • sectionFree p z (P.A i.val))
  rw [map_smul, smul_eq_mul, neg_mul]

end Box

end KSVacuum.Neumann
