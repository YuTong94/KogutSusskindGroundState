import KSVacuum.StarVolume
import KSVacuum.WeakGaussianShear

/-!
# Measurable elimination of the six-link stars
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume

open scoped ENNReal

namespace Star

variable {I J : Type} [Fintype I] [Fintype J]
    {f : (J → ℝ) → Batch I} {g : Batch I → (J → ℝ)}

def solve (I : Type) [Fintype I] (n : ℕ) (hn : 0 < n) : Batch I ≃ᵐ Batch I :=
  ((batch I (n:ℝ)⁻¹).equivOfDetNeZero (by rw [batch_det]; positivity)
    ).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

def correction (hf : Measurable f) (hg : Measurable g) :
    Batch I × (J → ℝ) ≃ᵐ Batch I × (J → ℝ) where
  toFun z := (z.1+f z.2,z.2-g (z.1+f z.2))
  invFun z := (z.1-f (z.2+g z.1),z.2+g z.1)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := (shear hf hg).measurable
  measurable_invFun := by
    have a : Measurable (fun z : Batch I × (J → ℝ) => z.2+g z.1) :=
      measurable_snd.add (hg.comp measurable_fst)
    exact (measurable_fst.sub (hf.comp a)).prodMk a

def eliminate (n : ℕ) (hn : 0 < n) (hf : Measurable f) (hg : Measurable g) :
    Batch I × (J → ℝ) ≃ᵐ Batch I × (J → ℝ) :=
  ((solve I n hn).prodCongr (.refl _)).trans (correction hf hg)

theorem eliminate_apply (n : ℕ) (hn : 0 < n) (hf : Measurable f) (hg : Measurable g)
    (x : Batch I) (u : J → ℝ) :
    eliminate n hn hf hg (x,u) =
      (batch I (n:ℝ)⁻¹ x + f u,u - g (batch I (n:ℝ)⁻¹ x + f u)) := rfl

theorem eliminate_law (n : ℕ) (hn : 0 < n) (hf : Measurable f) (hg : Measurable g) :
    MeasurePreserving (eliminate n hn hf hg) (volume.prod volume)
      (ENNReal.ofReal ((n:ℝ)^(24 * Fintype.card I)) • (volume.prod volume)) :=
  full_volume n hn hf hg

end Star

end KSVacuum.QuotientVolume
