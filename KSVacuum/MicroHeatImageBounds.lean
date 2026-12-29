import KSVacuum.MicroHeatImages
import KSVacuum.MicroHeatPairs

/-!
# Absolute estimates after pairing at the two poles
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

theorem geometric_control {f : ℕ → ℝ} {D : ℝ}
    (h : ∀ n, 0 ≤ f n ∧ f n ≤ D*(1/2:ℝ)^n) :
    f 0 ≤ (∑' n, f n) ∧ (∑' n, f n) ≤ 2*D := by
  have a := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left D
  have s := a.summable.of_nonneg_of_le (fun i => (h i).1) (fun i => (h i).2)
  refine ⟨by simpa using s.sum_le_tsum {0} (fun i _ => (h i).1),
    (s.tsum_le_tsum (fun i => (h i).2) a.summable).trans_eq ?_⟩
  rw [a.tsum_eq]
  ring

variable {t θ : ℝ} (ht : 0 < t) (hu : t ≤ 1)
include ht hu

theorem image_near (e : 0 < θ) (h : θ ≤ π/2) :
    oddGaussian t θ / 2 ≤ (∑' n, imageTerm t θ n) ∧
      (∑' n, imageTerm t θ n) ≤ oddGaussian t θ := by
  have g := geometric_control (near_pair ht hu e h)
  have d : 0 ≤ nearPair t θ 0 := (near_pair ht hu e h 0).1
  have y := image_hasSum ht θ
  have z : (∑' n, imageTerm t θ n) = oddGaussian t θ - ∑' n, nearPair t θ n := by
    rw [y.tsum_eq,int_pair y]
    unfold nearPair
    rw [tsum_neg,sub_neg_eq_add]
    simp [imageTerm]
  rw [z]
  constructor <;> linarith [g.1,g.2]

theorem image_far (e : π/2 ≤ θ) (h : θ < π) :
    2*(π-θ)*exp (-18*θ^2/t) ≤ (∑' n, imageTerm t θ n) ∧
      (∑' n, imageTerm t θ n) ≤ 16*(π-θ)*exp (-θ^2/t) := by
  have q (n : ℕ) : 0 ≤ farPair t θ n :=
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h.le))
      (exp_pos _).le).trans (far_pair ht hu e h n).1
  have g := geometric_control fun n => ⟨q n,(far_pair ht hu e h n).2⟩
  have z : (∑' n, imageTerm t θ n) = ∑' n, farPair t θ n :=
    (tsum_nat_add_neg_add_one (image_hasSum ht θ).summable).symm
  rw [z]
  exact ⟨(far_pair_zero ht hu e h).trans g.1,g.2.trans_eq (by ring)⟩

end KSVacuum.Physical.PW.Micro
