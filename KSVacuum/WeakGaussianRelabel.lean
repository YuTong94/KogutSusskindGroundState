import KSVacuum.WeakGaussianMultiply

/-!
# Moving a twisted quadratic monomial to its own root cell
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open KSVacuum.Hessian.Cover
open CircleLog

namespace Cells

variable {P I J : Type} {α B : ℝ}

open Matrix
variable [Fintype J] [DecidableEq J] {T : ℕ}
  (h : 0 < T) (O : Rotation J) (z : Space I T × J → ℝ)

variable [Fintype I] (t : Terms P I)

def occurrence (y : I → ℤ → J → ℝ) (s : ℤ) (a : J) (q : P) :=
  t.weight q * (y (t.left q).1 (s+(t.left q).2) a *
    y (t.right q).1 (s+(t.right q).2) a)

theorem at_left (q : P) :
    (∑ v, summand h O z t v q) =
    t.weight q * ∑ s : Fin T,
      (continuation h O z (t.left q).1 s.val ⬝ᵥ
       continuation h O z (t.right q).1 (s.val+t.delay q)) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_eq_single (t.left q).1]
  · rw [Finset.mul_sum]
    apply sum_congr rfl
    intro s _
    rw [dotProduct,Finset.mul_sum,continued_at]
    apply sum_congr rfl
    intro a _
    simp [summand,Terms.row]
    ring
  · intro j _ d
    simp [summand,Terms.row,d.symm]
  simp

theorem at_cell (q : P) :
    (∑ v, summand h O z t v q) =
    ∑ s : Fin T, ∑ a, occurrence t (continuation h O z) s.val a q := by
  rw [at_left,Terms.delay,← shift_dot,Finset.mul_sum]
  simp only [occurrence,dotProduct,mul_sum]

variable {t}

theorem occurrence_sum (u : t.Control α B) (p : 0 ≤ α) (s : ℤ) (a : J) :
    Summable (occurrence t (continuation h O z) s a) := by
  refine mass_test (Terms.all_mass u p)
    (mul_nonneg (cap_nonneg z) (cap_nonneg z)) ?_
  intro q
  rw [abs_mul]
  exact mul_le_mul (continuation_le h O z _ _ _) (continuation_le h O z _ _ _)
    (abs_nonneg _) (cap_nonneg z)

theorem occurrence_image (u : t.Control α B) (p : 0 ≤ α) :
    z ⬝ᵥ spatial T O t.H *ᵥ z =
      ∑ s : Fin T, ∑ a, ∑' q, occurrence t (continuation h O z) s.val a q := by
  have b (s : Fin T) (_ : s ∈ univ) : Summable (fun q =>
      ∑ a, occurrence t (continuation h O z) s.val a q) :=
    summable_sum (fun a _ => occurrence_sum h O z u p s.val a)
  rw [all_rows h O z u p]
  simp_rw [at_cell h O z t]
  rw [Summable.tsum_finsetSum b]
  exact sum_congr rfl fun s _ => Summable.tsum_finsetSum
    (fun a _ => occurrence_sum h O z u p s.val a)

end Cells

end KSVacuum.Weak.Gaussian
