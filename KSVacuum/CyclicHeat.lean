import KSVacuum.HeatTest

/-!
# Cyclic permutation between different heat spectra

In particular the basis used for the short heat interval can be
changed from unpinned to pinned modes in the product trace.
-/

noncomputable section
open MeasureTheory Filter Topology InnerProductSpace
open scoped InnerProductSpace
namespace KSVacuum.Transfer
open Insertion
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

namespace Expansion
variable (e : Expansion μ) (B W : Space μ →L[ℝ] Space μ)

variable (k : Expansion μ)

def crossTest (i j : ℕ) :=
  e.a i * k.a j * (⟪k.b j,B (e.b i)⟫_ℝ * ⟪k.b j,e.b i⟫_ℝ)

theorem cross_sum : Summable (fun p : ℕ × ℕ => e.crossTest B k p.1 p.2) := by
  apply Summable.of_norm_bounded
    ((e.sum.mul_of_nonneg k.sum e.pos k.pos).mul_right ‖B‖)
  rintro ⟨i,j⟩
  rw [crossTest,norm_mul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (e.pos i) (k.pos j))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (e.pos i) (k.pos j))
  rw [norm_mul]
  have t := mul_le_mul (norm_inner_le_norm (𝕜 := ℝ) (k.b j) (B (e.b i)))
    (norm_inner_le_norm (𝕜 := ℝ) (k.b j) (e.b i)) (norm_nonneg _) (by positivity)
  simp only [e.orth.norm_eq_one,k.orth.norm_eq_one,one_mul,mul_one] at t
  exact t.trans ((B.le_opNorm _).trans_eq (by rw [e.orth.norm_eq_one,mul_one]))

theorem cross_row (i : ℕ) :
    HasSum (e.crossTest B k i) (e.a i * ⟪e.b i,(k.op * B) (e.b i)⟫_ℝ) := by
  rw [real_inner_comm]
  apply ((k.pairing (B (e.b i)) (e.b i)).mul_left (e.a i)).congr_fun
  intro j
  rw [crossTest,mul_assoc]

theorem cross_column (j : ℕ) :
    HasSum (fun i => e.crossTest B k i j) (k.a j * ⟪k.b j,(B * e.op) (k.b j)⟫_ℝ) := by
  apply (((innerSL ℝ (k.b j)).hasSum (B.hasSum (e.series (k.b j)))).mul_left (k.a j)).congr_fun
  intro i
  rw [crossTest,innerSL_apply_apply,map_smul,real_inner_smul_right,real_inner_comm (k.b j) (e.b i)]
  ring

theorem test_cycle : e.test (k.op * B) = k.test (B * e.op) := by
  have d : Summable (Function.uncurry (e.crossTest B k)) := e.cross_sum B k
  exact (tsum_congr fun i => (e.cross_row B k i).tsum_eq.symm).trans
    (d.tsum_comm.symm.trans (tsum_congr fun j => (e.cross_column B k j).tsum_eq))

end Expansion
end KSVacuum.Transfer
