import KSVacuum.WeakGaussianContinue

/-!
# The image exponent and the unique output slot at each displacement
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

theorem wrap_eq (s : Fin T) (m : ℤ) :
    (s.val:ℤ) - (residue h (s.val+m)).val + m = ((s.val+m)/T)*T := by
  rw [residue_cast]
  linarith only [Int.emod_add_ediv_mul (s.val+m) (T:ℤ)]

theorem wrap_unique (s t : Fin T) (m : ℤ)
    (e : (T:ℤ) ∣ (s.val:ℤ)-t.val+m) : t = residue h (s.val+m) := by
  obtain ⟨q,w⟩ := e
  have a : (s.val:ℤ)+m = t.val + q*T := by linarith
  apply Fin.ext
  have b : ((residue h (s.val+m)).val:ℤ) = t.val := by
    rw [residue_cast,a,Int.add_mul_emod_self_right,Int.emod_eq_of_lt
      (by simp) (by exact_mod_cast t.isLt)]
  exact_mod_cast b.symm

theorem portion_sum (s : Fin T) (j : I) (v : ℤ → ℝ) (a : J) (m : ℤ) :
    (∑ t : Fin T, ∑ b : J,
      portion T O v ((s.val:ℤ)-t.val) a b m * z ((j,t),b)) =
      v m * continuation h O z j (s.val+m) a := by
  rw [sum_eq_single (residue h (s.val+m))]
  · rw [continuation,mulVec,dotProduct,mul_sum]
    apply sum_congr rfl
    intro b _
    rw [portion,wrap_eq,ite_eq_left (dvd_mul_left _ _),
      Int.mul_ediv_cancel _ (by exact_mod_cast h.ne'),mul_assoc]
  · intro t _ e
    have k : ¬(T:ℤ) ∣ (s.val:ℤ)-t.val+m := fun u => e (wrap_unique h s t m u)
    simp [portion,k]
  simp

end Cells

end KSVacuum.Weak.Gaussian
