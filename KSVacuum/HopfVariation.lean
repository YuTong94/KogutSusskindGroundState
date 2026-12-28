import KSVacuum.HopfRestriction

/-!
# Uniform chord variation of every polynomial wave in the one-link cutoff
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Quaternion unitInterval
namespace KSVacuum.Quadrature.Hopf
open Haar

set_option maxRecDepth 8000

open Physical Physical.Tensor Physical.Test Finset
open scoped InnerProductSpace ComplexConjugate

variable {n k : ℕ} {f g : Functions₁}

theorem wave_variation (hf : f ∈ polys n) (p q : GroupQ) :
    ‖f q - f p‖ ≤ 5*((n:ℝ)+1)^4 * ‖reprQ q-reprQ p‖ * ‖toWave f‖ := by
  obtain ⟨a,z,hz,rfl⟩ := through p q
  obtain ⟨P,hd,he⟩ := a.clears p hf
  let B := ((n:ℝ)+1)^2 * ‖toWave f‖
  have b (w : ℂ) (h : ‖w‖ = 1) : ‖P.eval w‖ ≤ B := by
    rw [he w h,norm_mul,norm_pow,h,one_pow,one_mul]
    exact eval_bound hf _
  have l := polynomial_bound (Nat.lt_succ_of_le hd) b hz norm_one
  rw [he z hz,he 1 norm_one,a.circle_one,one_pow,one_mul] at l
  have r := unit_power hz (norm_one : ‖(1:ℂ)‖ = 1) n
  rw [one_pow] at r
  have e := mul_le_mul r (eval_bound hf p) (norm_nonneg _) (by positivity)
  rw [← norm_mul,sub_mul,one_mul,norm_sub_rev] at e
  have x := a.circle_chord p z 1 hz norm_one
  rw [a.circle_one] at x
  have scaled (v : ℂ) : ‖v‖ = ‖z^n*v‖ := by rw [norm_mul,norm_pow,hz,one_pow,one_mul]
  rw [x,scaled (f _ - f p),mul_sub]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (f p) _).trans
  apply (add_le_add l e).trans
  dsimp [B]
  push_cast
  have k : ((2*(n:ℝ)+1)^2+n)*((n:ℝ)+1)^2 ≤ 5*((n:ℝ)+1)^4 := by
    nlinarith only [show 0 ≤ ((n:ℝ)^2+5*n+4)*((n:ℝ)+1)^2 by positivity]
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k (norm_nonneg (z-1)))
    (norm_nonneg (toWave f)) using 1
  ring

theorem sample_variation (hf : f ∈ polys n) {M : ℕ} (x : Input M)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (h : 1/(M:ℝ) ≤ r^2) :
    ‖f (sample x) - f (node (index x))‖ ≤
      90*((n:ℝ)+1)^4*r * ‖toWave f‖ := by
  apply (wave_variation hf _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left (sample_chord x hr hr' h)
    (by positivity : 0 ≤ 5*((n:ℝ)+1)^4)).trans_eq (by ring)

end KSVacuum.Quadrature.Hopf
