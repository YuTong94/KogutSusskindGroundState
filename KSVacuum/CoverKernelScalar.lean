import KSVacuum.CoverKernelAttach
import KSVacuum.CoverKernelRate

/-!
# Fourth-order comparison of scalar contributions even after division by the spacing
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Hessian.Cover

namespace Sheets

open Local Local.Block
variable {I A B Ω Ξ : Type} {α C D : ℝ}
variable {n m l : ℕ} {p : I → Grid.Sites n m l}
variable {P : Block (Lift I) A Ω} {Q : Block (Lift I) B Ξ}


open Connected

variable [Fintype I]

theorem Rooted.fundamental (h : Rooted p P α C) (R : A → A → Prop) (a : A)
    (lift : I → Sheet) :
    |(∑ i : I, value (base P) id R a i) - (∑ i : I, value (roll P) id R a (i,lift i))| ≤
      Fintype.card I * (exp (-(α/2)*(shortest n m l:ℝ))*C) := by
  rw [← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun i _ => h.compare R a (i,lift i))

theorem Rooted.scalar (h : Rooted p P α C) (R : A → A → Prop) (a : A)
    (lift : I → Sheet) {z : ℝ} (v : 0 < z)
    (e : exp (-(α/2)*(shortest n m l:ℝ)) ≤ z^5) :
    |z⁻¹*((∑ i : I, value (base P) id R a i) -
      (∑ i : I, value (roll P) id R a (i,lift i)))| ≤ Fintype.card I * (C*z^4) := by
  rw [abs_mul,abs_of_pos (inv_pos.mpr v)]
  apply (mul_le_mul_of_nonneg_left (h.fundamental R a lift) (inv_pos.mpr v).le).trans
  have b := mul_le_mul_of_nonneg_left (scalar_rate v e) h.cost
  convert mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (Fintype.card I)) using 1
  ring

end Sheets

end KSVacuum.Hessian.Cover
