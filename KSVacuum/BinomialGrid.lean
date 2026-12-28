import Mathlib.Analysis.SpecialFunctions.Bernstein

/-!
# Coordinate errors on a tensor Bernstein grid

A marginal of the tensor weights has the original binomial law.
A scalar second-moment estimate then controls the expected sum of
absolute errors, with a factor equal to the number of coordinates.
-/

noncomputable section
open Finset
open scoped unitInterval Classical
namespace KSVacuum.Quadrature

variable {k : ℕ} {b : ℝ}

theorem binomial_error (hk : 0 < k) (hb : 0 < b) (he : b^2 = k) (x : I) :
    ∑ a : Fin (k+1), |(x:ℝ)-bernstein.z a| * bernstein k a x ≤ 1/b := by
  have v := bernstein.variance hk.ne' x
  have e (t : ℝ) : |t| ≤ (b^2*t^2+1)/(2*b) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (b*|t|-1),congrArg (fun z : ℝ => b^2*z) (sq_abs t)]
  calc
    _ ≤ ∑ a : Fin (k+1), (b^2*((x:ℝ)-bernstein.z a)^2+1)/(2*b)*bernstein k a x :=
      sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (e _) bernstein_nonneg
    _ = (b^2*((x:ℝ)*(1-x)/k)+1)/(2*b) := by
      simp_rw [div_mul_eq_mul_div,add_mul,one_mul,mul_assoc]
      rw [← sum_div,sum_add_distrib,← mul_sum,bernstein.probability,v]
    _ ≤ 1/b := by
      have p : 0 < (k:ℝ) := by positivity
      rw [he,mul_div_cancel₀ _ p.ne',div_le_div_iff₀ (by positivity) hb]
      nlinarith only [mul_nonneg hb.le (sq_nonneg ((x:ℝ)-1/2)),hb]

variable {ι : Type} [Fintype ι]

def weightsAt (k : ℕ) (x : ι → I) (a : ι → Fin (k+1)) := ∏ i, bernstein k (a i) (x i)

theorem weight_nonneg (x : ι → I) (a : ι → Fin (k+1)) : 0 ≤ weightsAt k x a :=
  prod_nonneg fun _ _ => bernstein_nonneg

variable [DecidableEq ι]

theorem weights_total (k : ℕ) (x : ι → I) : ∑ a, weightsAt k x a = 1 := by
  rw [show weightsAt k x = fun a : ι → Fin (k+1) =>
      ∏ i, bernstein k (a i) (x i) from rfl,
    ← Fintype.prod_sum (fun i (j : Fin (k+1)) => bernstein k j (x i))]
  simp

theorem marginal (x : ι → I) (i : ι) (f : Fin (k+1) → ℝ) :
    ∑ a : ι → Fin (k+1), f (a i) * weightsAt k x a =
      ∑ j, f j * bernstein k j (x i) := by
  let g (l : ι) (j : Fin (k+1)) := (if l = i then f j else 1) * bernstein k j (x l)
  calc
    _ = ∑ a : ι → Fin (k+1), ∏ l, g l (a l) := by
      apply sum_congr rfl
      intro a _
      rw [show (∏ l, g l (a l)) = _ from prod_mul_distrib,weightsAt]
      simp
    _ = ∏ l, ∑ j, g l j := (Fintype.prod_sum g).symm
    _ = _ := by
      rw [prod_eq_single_of_mem i (mem_univ _) (fun l _ h => by simp [g,h])]
      simp [g]

def deviation (x y : ι → I) := ∑ i, |(x i:ℝ) - y i|

theorem total_deviation (hk : 0 < k) (hb : 0 < b) (he : b^2 = k) (x : ι → I) :
    ∑ a : ι → Fin (k+1), deviation x (bernstein.z ∘ a) * weightsAt k x a ≤
      (Fintype.card ι:ℝ)/b := by
  simp only [deviation,Function.comp_apply,sum_mul]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : ι, 1/b := by
      refine sum_le_sum fun i _ => ?_
      rw [marginal x i (fun a => |(x i:ℝ)-bernstein.z a|)]
      exact binomial_error hk hb he _
    _ = _ := by simp [div_eq_mul_inv]

end KSVacuum.Quadrature
