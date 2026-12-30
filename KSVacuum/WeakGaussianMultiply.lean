import KSVacuum.WeakGaussianPlain
import KSVacuum.WeakGaussianImageRow

/-!
# Real matrix action as the sum of all lifted row occurrences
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

variable [Fintype I] {t : Terms P I}

theorem multiply (u : t.Control α B) (p : 0 ≤ α) (i : I) (s : Fin T) (a : J) :
    (spatial T O t.H *ᵥ z) ((i,s),a) =
    ∑' q, t.row i q * continuation h O z (t.right q).1 (s.val+t.delay q) a := by
  have e (j : I) : Summable (fun m => t.H m i j) :=
    ((Terms.entry_mass u p i).summable.prod_factor j).of_norm_bounded
      (fun m => (Real.norm_eq_abs _).le)
  let f := fun v : I × ℤ => continuation h O z v.1 (s.val+v.2) a
  have g : ∀ v, |f v| ≤ cap z := fun _ => continuation_le h O z _ _ _
  refine Eq.trans ?_ (Terms.apply_push u p i (cap_nonneg z) f g)
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,spatial,Matrix.of_apply]
  exact sum_congr rfl fun j _ => image_row h O z (e j) s j a

def summand (t : Terms P I) (v : Space I T × J) (q : P) :=
  z v * (t.row v.1.1 q *
    continuation h O z (t.right q).1 (v.1.2.val+t.delay q) v.2)

theorem summand_sum (u : t.Control α B) (p : 0 ≤ α) (v : Space I T × J) :
    Summable (summand h O z t v) :=
  (mass_test (f := fun q =>
      continuation h O z (t.right q).1 (v.1.2.val+t.delay q) v.2)
    (Terms.row_mass u p v.1.1) (cap_nonneg z) (fun _ => continuation_le h O z _ _ _)).mul_left _

theorem all_rows (u : t.Control α B) (p : 0 ≤ α) :
    z ⬝ᵥ (spatial T O t.H *ᵥ z) = ∑' q, ∑ v, summand h O z t v q := by
  rw [Summable.tsum_finsetSum (fun v _ => summand_sum h O z u p v),dotProduct]
  apply sum_congr rfl
  rintro ⟨⟨i,s⟩,a⟩ _
  rw [multiply h O z u p]
  simp only [summand,tsum_mul_left]

end Cells

end KSVacuum.Weak.Gaussian
