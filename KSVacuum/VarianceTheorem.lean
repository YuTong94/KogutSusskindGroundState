import KSVacuum.VarianceEndpoints

/-!
# The cubic polynomial for the logarithm of the normalized Gaussian integral
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance

variable {I : Type} [Fintype I] {z t D R : ℝ} {x : I → ℝ}
  {f g : (I → ℝ) → ℝ} {p : (I → ℝ) → I → ℝ}
  {U : ℕ → (I → ℝ) → ℝ} {i : I}

def normalized (z : ℝ) (f : (I → ℝ) → ℝ) :=
  (∫ x, weight z f x) / (√(2*π*z))^Fintype.card I

namespace Data
variable (h : Data p U) (v : CompactRange p)
include h v

theorem heat (q : Price U D) (hz : 0 < z) (hu : z ≤ 1) :
    0 < normalized z (cubic z U) ∧
      |-log (normalized z (cubic z U)) - polynomial U z| ≤ 82*D*z^4 := by
  have a := h.comparison v hz hu q
  have e := h.total_pos v hz 0
  rw [total_zero] at e
  rw [total_zero,total_one U hz,log_mul (by positivity) (by positivity),log_exp] at a
  rw [normalized,log_div e.ne' (by positivity)]
  refine ⟨by positivity,?_⟩
  convert a using 2
  ring

theorem finite_volume :
    ∃ C, 0 ≤ C ∧ ∀ z, 0 < z → z ≤ 1 →
      |-log (normalized z (cubic z U)) - polynomial U z| ≤ C*z^4 := by
  obtain ⟨D,q⟩ := h.price v
  exact ⟨82*D,mul_nonneg (by norm_num) q.nonneg,fun _ hz hu => (h.heat v q hz hu).2⟩

theorem interpolation (q : Price U D) (hz : 0 < z) (hu : z ≤ 1) :
    |(∫ t in (0:ℝ)..1, average z (cubic z U) t) - polynomial U z| ≤ 82*D*z^4 := by
  obtain ⟨B,_,b⟩ := (h.cubic_reg z).bounded v
  have u := interpolate (h.cubic_reg z).smooth.continuous b hz
  have a := h.comparison v hz hu q
  rw [total_zero,total_one U hz,log_mul (by positivity) (by positivity),log_exp] at a
  convert a using 2
  linarith

theorem restricted (q : Price U D) (hz : 0 < z) (hu : z ≤ 1)
    {E A : (I → ℝ) → ℝ} {S : Set (I → ℝ)} {a : ℝ}
    (e : Hessian.expansion E A (cubic z U) S a z) :
    let Z := ∫ x in S, exp (-E x/z - A x)
    0 < Z ∧ |-log Z - (E 0/z - log ((√(2*π*z))^Fintype.card I) + polynomial U z)| ≤
      82*D*z^4 + 4*Fintype.card I*Scales.tail (a^2/4) z := by
  obtain ⟨r,s⟩ := abs_le.mp (h.interpolation v q hz hu)
  obtain ⟨g,b,l⟩ := e
  exact ⟨g,abs_le.mpr ⟨by linarith,by linarith⟩⟩

end Data

end KSVacuum.Perturbed.Variance
