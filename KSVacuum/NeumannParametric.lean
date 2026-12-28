import KSVacuum.NeumannDensity
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiating normalized Gibbs integrals on a fixed compact box
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

open Filter Topology
variable [Fintype I]

/-- A path of potentials with a jointly continuous parameter derivative. -/
structure Variation (U dU : ℝ → Fn I) : Prop where
  cont : Continuous (fun z : ℝ × (I → ℝ) => U z.1 z.2)
  dcont : Continuous (fun z : ℝ × (I → ℝ) => dU z.1 z.2)
  deriv : ∀ t x, HasDerivAt (fun s => U s x) (dU t x) t

namespace Box
variable (B : Box I)

theorem derivative {f g : ℝ → Fn I}
    (hg : Continuous (fun z : ℝ × (I → ℝ) => g z.1 z.2))
    (d : ∀ t x, HasDerivAt (fun s => f s x) (g t x) t) (t : ℝ) :
    HasDerivAt (fun s => B.J (f s)) (B.J (g t)) t := by
  let S := Icc (t-1) (t+1)
  have hs : S ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have k : IsCompact (S ×ˢ B.carrier) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, h⟩ := k.exists_bound_of_continuousOn hg.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => f t x) (F' := fun t x => g t x) (bound := fun _ => C) hs
    (Eventually.of_forall fun s => (f s).continuous.aestronglyMeasurable)
    (B.integrable (f t)) (g t).continuous.aestronglyMeasurable ?_
    (B.integrable (ContinuousMap.const _ C)) (Eventually.of_forall fun x s _ => d s x)).2
  filter_upwards [ae_restrict_mem (μ := volume) (s := B.carrier) measurableSet_Icc] with x hx
  exact fun s hs => h (s,x) ⟨hs,hx⟩

end Box

namespace Variation
variable {U dU : ℝ → Fn I} (h : Variation U dU) (B : Box I)
include h

theorem weight (f : Fn I) (t : ℝ) :
    HasDerivAt (fun s => B.W (U s) f) (-B.W (U t) (f * dU t)) t := by
  rw [Box.W_apply, ← map_neg]
  apply B.derivative (f := fun s => boltz (U s) * f)
    (g := fun s => -(boltz (U s) * (f * dU s)))
  · simp only [neg_apply, mul_apply, boltz_apply]
    exact ((h.cont.neg.rexp).mul ((f.continuous.comp continuous_snd).mul h.dcont)).neg
  · intro s x
    simp only [neg_apply, mul_apply, boltz_apply]
    convert ((h.deriv s x).neg.exp.mul_const (f x)) using 1
    simp only [Pi.neg_apply]
    ring

theorem partition (t : ℝ) :
    HasDerivAt (fun s => B.Z (U s)) (-B.W (U t) (dU t)) t := by
  simpa only [Box.Z_W, one_mul] using h.weight B 1 t

theorem logZ (t : ℝ) :
    HasDerivAt (fun s => log (B.Z (U s))) (-B.avg (U t) (dU t)) t := by
  convert (h.partition B t).log (B.Z_pos _).ne' using 1
  rw [Box.avg_apply, Box.Z_W, neg_div]

theorem mean (f : Fn I) (t : ℝ) :
    HasDerivAt (fun s => B.avg (U s) f)
      (-(B.avg (U t) (f * dU t) - B.avg (U t) f * B.avg (U t) (dU t))) t := by
  simp only [Box.avg_apply, ← Box.Z_W]
  convert (h.weight B f t).div (h.partition B t) (B.Z_pos _).ne' using 1
  have z := B.Z_pos (U t)
  field_simp
  ring

end Variation

end KSVacuum.Neumann
