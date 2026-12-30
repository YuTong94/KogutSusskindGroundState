import KSVacuum.WeakGaussianGauge
import KSVacuum.WeakGaussianReduction
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Exact determinant integral for one longitudinal time plane
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Oscillator Haar Coordinates
open scoped Quaternion
variable {N M n k K m : ℕ} (hn : 0 < N) (r : Plan N M)
  {σ δ α x : ℝ} (Ω : GroupQ)

open Matrix

abbrev GaugeSlot (hn : 0 < N) := Coordinates.Time hn × Fin 3

def basedLaplacian : Matrix (GaugeSlot hn) (GaugeSlot hn) ℝ :=
  gram ℝ (differences hn ∘ Pi.basisFun ℝ (GaugeSlot hn))

theorem basedLaplacian_pos : (basedLaplacian hn).PosDef :=
  posDef_gram_of_linearIndependent
    ((Pi.basisFun ℝ (GaugeSlot hn)).linearIndependent.map' (differences hn)
      (LinearMap.ker_eq_bot.mpr (differences_injective hn)))

theorem basedLaplacian_energy (v : Gauge hn) :
    v ⬝ᵥ basedLaplacian hn *ᵥ v =
      Hodge.totalMass N (Linear.gradient (based hn v)) := by
  have h := star_dotProduct_gram_mulVec (differences hn ∘ Pi.basisFun ℝ (GaugeSlot hn)) v v
  have p := (Pi.basisFun ℝ (GaugeSlot hn)).sum_repr v
  simp only [Pi.basisFun_repr] at p
  simp only [star_trivial,Function.comp_apply, ← map_smul, ← map_sum,p,
    real_inner_self_eq_norm_sq] at h
  exact h.trans (sample_norm N _)

def gaugeEnergy (a : ℝ) (v : Gauge hn) :=
  Hodge.totalMass N (Linear.gradient (based hn v)) / (2*a)

theorem gaugeVolume (ha : 0 < x) :
    mass (gaugeEnergy hn x) = (√(2*π*x))^Fintype.card (GaugeSlot hn) / √(basedLaplacian hn).det := by
  rw [← CircleLog.gaussian_volume (basedLaplacian_pos hn) ha]
  unfold mass CircleLog.gaussian
  apply integral_congr_ae
  filter_upwards with v
  rw [basedLaplacian_energy,gaugeEnergy]
  congr 1
  ring

theorem gaugeVolume_pos (ha : 0 < x) : 0 < mass (gaugeEnergy hn x) := by
  rw [gaugeVolume hn ha]
  have := (basedLaplacian_pos hn).det_pos
  positivity

end KSVacuum.Weak.Gaussian
