import KSVacuum.WeakGaussianInitial

/-!
# The free oscillator normalization including the zero frequencies
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.Weak.Gaussian.Spatial

open Matrix
open scoped Quaternion

open Hodge Oscillator Initialization QuotientVolume
variable {N M : ℕ} (hn : 0 < N) (r : Plan N M)

/-- A mode with zero frequency uses the particle kernel. -/
def frequencyFactor (σ ω : ℝ) : ℝ :=
  √((if ω = 0 then 1/σ else ω / sinh (σ*ω)) / (2*π))

def oscillatorConstant (σ : ℝ) : ℝ :=
  ∏ i : Index N, frequencyFactor σ (freq hn r 0 i)

theorem amplitude_mode {σ : ℝ} (hσ : 0 < σ) (i : Index N) :
    √(1/(2*π)) / Mesh.radius hn r σ i = frequencyFactor σ (freq hn r 0 i) := by
  rw [← sqrt_sq (Mesh.radius_pos hn r hσ i).le,Mesh.radius_sq hn r hσ,
    ← sqrt_div (by positivity),frequencyFactor,Mesh.length,Mesh.ratio]
  apply congrArg Real.sqrt
  have a := freq_nonneg hn r 0 i
  by_cases b : freq hn r 0 i = 0
  · rw [b,mul_zero,ite_eq_left rfl,ite_eq_left rfl,mul_one]
    ring
  have u := mul_pos hσ (lt_of_le_of_ne a (Ne.symm b))
  have w := sinh_pos_iff.mpr u
  rw [ite_eq_right u.ne',ite_eq_right b]
  field_simp

theorem oscillator_constant {σ : ℝ} (hσ : 0 < σ) :
    Mesh.amplitude hn r σ = oscillatorConstant hn r σ := by
  unfold Mesh.amplitude oscillatorConstant
  exact prod_congr rfl fun i _ => amplitude_mode hn r hσ i

end KSVacuum.Weak.Gaussian.Spatial
