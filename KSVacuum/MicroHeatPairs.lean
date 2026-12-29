import KSVacuum.MicroHeatGeometry

/-!
# Pairing the odd Gaussian terms about each endpoint of the class interval
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

def nearPair (t θ : ℝ) (n : ℕ) :=
  -(imageTerm t θ (n+1) + imageTerm t θ (-(n+1)))

def farPair (t θ : ℝ) (n : ℕ) :=
  imageTerm t θ n + imageTerm t θ (-(n+1))

theorem near_pair_eq (t θ : ℝ) (n : ℕ) :
    nearPair t θ n = oddGaussian t (2*π*(n+1:ℝ)-θ) - oddGaussian t (2*π*(n+1:ℝ)+θ) := by
  unfold nearPair imageTerm
  push_cast
  rw [show θ+2*π * (-(n+1:ℝ)) = -(2*π*(n+1:ℝ)-θ) by ring,odd_neg,add_comm θ]
  ring

theorem far_pair_eq (t θ : ℝ) (n : ℕ) :
    farPair t θ n = oddGaussian t (θ+2*π*n) - oddGaussian t (2*π*(n+1:ℝ)-θ) := by
  unfold farPair imageTerm
  push_cast
  rw [show θ+2*π * (-(n+1:ℝ)) = -(2*π*(n+1:ℝ)-θ) by ring,odd_neg,← sub_eq_add_neg]

variable {t θ : ℝ} (ht : 0 < t) (hu : t ≤ 1)
include ht hu

theorem near_pair (e : 0 < θ) (h : θ ≤ π/2) (n : ℕ) :
    0 ≤ nearPair t θ n ∧ nearPair t θ n ≤ oddGaussian t θ / 32 * (1/2:ℝ)^n := by
  have a := near_left h n
  have b := odd_gap ht hu (by linarith [Nat.cast_nonneg (α := ℝ) n] :
    1 ≤ 2*π*(n+1:ℝ)-θ) (by linarith : 2*π*(n+1:ℝ)-θ < 2*π*(n+1:ℝ)+θ)
  rw [near_pair_eq]
  constructor
  · exact (mul_nonneg (by linarith) (exp_pos _).le).trans b.1
  refine b.2.trans ?_
  rw [show 2*π*(n+1:ℝ)+θ-(2*π*(n+1:ℝ)-θ) = 2*θ by ring,oddGaussian]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (near_decay ht hu e h n) (by norm_num : (0:ℝ) ≤ 4))
    (by positivity : 0 ≤ 2*θ)).trans_eq (by ring)

theorem far_pair (e : π/2 ≤ θ) (h : θ < π) (n : ℕ) :
    2*(π-θ)*exp (-2*(2*π*(n+1:ℝ)-θ)^2/t) ≤ farPair t θ n ∧
    farPair t θ n ≤ 8*(π-θ)*exp (-θ^2/t)*(1/2:ℝ)^n := by
  have b := odd_gap ht hu (far_left e n) (by linarith : θ+2*π*n < 2*π*(n+1:ℝ)-θ)
  rw [show 2*π*(n+1:ℝ)-θ-(θ+2*π*n) = 2*(π-θ) by ring] at b
  rw [far_pair_eq]
  refine ⟨b.1,b.2.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (far_decay ht hu e n) (by norm_num : (0:ℝ) ≤ 4))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr h.le))).trans_eq (by ring)

theorem far_pair_zero (e : π/2 ≤ θ) (h : θ < π) :
    2*(π-θ)*exp (-18*θ^2/t) ≤ farPair t θ 0 := by
  refine le_trans ?_ (far_pair ht hu e h 0).1
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (sub_nonneg.mpr h.le))
  apply exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ ht.le
  rw [Nat.cast_zero]
  nlinarith [mul_nonneg (by linarith : 0 ≤ 2*θ-π) (by linarith [pi_pos] : 0 ≤ θ+π)]

end KSVacuum.Physical.PW.Micro
