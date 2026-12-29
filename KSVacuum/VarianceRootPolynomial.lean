import KSVacuum.VarianceRootSplit
import KSVacuum.VarianceTheorem

/-!
# Summing rooted coefficients gives the scalar Gaussian polynomial
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

variable {I : Type} [Fintype I] {x : I → ℝ} {f g : (I → ℝ) → ℝ}
  {p : (I → ℝ) → I → ℝ} {i : I} {U A : Fields I} {r s n : ℕ}
variable {J : Type} [Fintype J] {W : J → Fields I} {z D : ℝ}

/-- The coefficient of the power indexed by `n` at one chosen root. -/
def part (U A : Fields I) (n : ℕ) (x : I → ℝ) :=
  ∑ s ∈ range (n+1), portion U A s (n-s) x

def contribution (U A : Fields I) (z : ℝ) := ∑ n ∈ range 4, z^n * part U A n 0

theorem part_regular (h : Data p U) (a : Data p A) (n : ℕ) :
    Regular p (part U A n) :=
  Regular.sum (A := fun s => portion U A s (n-s)) fun s _ => portion_regular h a s _

theorem part_zero (U A : Fields I) (x : I → ℝ) : part U A 0 x = A 0 x := by
  simp [part,seed]

theorem part_one (U A : Fields I) (x : I → ℝ) :
    part U A 1 x = A 1 x + (lap (A 0) x - join (A 0) (U 0) x)/2 := by
  have e := step U A 0 0 x
  norm_num [part,seed,initial,sum_range_succ] at e ⊢
  linarith

namespace Split
variable (d : Split p U W)
include d

theorem diagonal (n : ℕ) (x : I → ℝ) :
    (∑ s ∈ range (n+1), coeff U s (n-s) x) = ∑ j, part U (W j) n x := by
  unfold part
  rw [sum_comm (s := (univ : Finset J))]
  exact sum_congr rfl fun s _ => congrFun (d.components s (n-s)) x

theorem polynomial_sum (z : ℝ) :
    polynomial U z = ∑ j, contribution U (W j) z := by
  rw [polynomial_eq]
  unfold contribution
  rw [sum_comm (s := (univ : Finset J))]
  exact sum_congr rfl fun n _ => by rw [d.diagonal,mul_sum]

theorem heat (v : CompactRange p) (q : Price U D) (hz : 0 < z) (hu : z ≤ 1) :
    0 < normalized z (cubic z U) ∧
      |-log (normalized z (cubic z U)) - ∑ j, contribution U (W j) z| ≤ 82*D*z^4 := by
  rw [← d.polynomial_sum]
  exact d.data.heat v q hz hu

theorem restricted (v : CompactRange p) (q : Price U D) (hz : 0 < z) (hu : z ≤ 1)
    {E A : (I → ℝ) → ℝ} {S : Set (I → ℝ)} {a : ℝ}
    (e : Hessian.expansion E A (cubic z U) S a z) :
    let Z := ∫ x in S, exp (-E x/z - A x)
    0 < Z ∧ |-log Z - (E 0/z - log ((√(2*π*z))^Fintype.card I) +
      ∑ j, contribution U (W j) z)| ≤ 82*D*z^4 + 4*Fintype.card I*Scales.tail (a^2/4) z := by
  rw [← d.polynomial_sum]
  exact d.data.restricted v q hz hu e

end Split

end KSVacuum.Perturbed.Variance.Roots
