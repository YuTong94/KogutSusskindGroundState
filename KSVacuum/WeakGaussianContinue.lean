import KSVacuum.WeakGaussianTerms
import KSVacuum.LinkDirections

/-!
# Orthogonal continuation of a finite ring to all cell times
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

def continuation (i : I) (t : ℤ) : J → ℝ :=
  (O^(t/T)).val *ᵥ fun a => z ((i,residue h t),a)

theorem continued_at (i : I) (s : Fin T) :
    continuation h O z i s.val = fun a => z ((i,s),a) := by
  rw [continuation,residue_nat,Int.ediv_eq_zero_of_lt (by simp)
    (by exact_mod_cast s.isLt),zpow_zero]
  exact one_mulVec _

theorem continued_add (i : I) (t q : ℤ) :
    continuation h O z i (t+q*T) = (O^q).val *ᵥ continuation h O z i t := by
  have r : residue h (t+q*T) = residue h t := by
    apply Fin.ext
    exact_mod_cast (show ((residue h (t+q*T)).val:ℤ) = (residue h t).val by
      rw [residue_cast,residue_cast,Int.add_mul_emod_self_right])
  rw [continuation,continuation,r,Int.add_mul_ediv_right _ _ (by exact_mod_cast h.ne'),
    add_comm (t/(T:ℤ)),_root_.zpow_add,Matrix.mulVec_mulVec]
  rfl

theorem orthogonal_dot (x y : J → ℝ) :
    (O.val *ᵥ x) ⬝ᵥ (O.val *ᵥ y) = x ⬝ᵥ y := by
  have e : O.valᵀ * O.val = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial,← star_eq_conjTranspose]
    exact O.property.1
  rw [dotProduct_mulVec,← vecMul_transpose,vecMul_vecMul,e,vecMul_one]

theorem shift_dot (i j : I) (k m : ℤ) :
    (∑ s : Fin T, continuation h O z i (s.val+k) ⬝ᵥ continuation h O z j (s.val+m)) =
    ∑ s : Fin T, continuation h O z i s.val ⬝ᵥ
      continuation h O z j (s.val+(m-k)) := by
  let f := fun t : ℤ => continuation h O z i t ⬝ᵥ continuation h O z j (t+(m-k))
  have p : Function.Periodic f (T:ℤ) := by
    intro t
    unfold f
    rw [add_right_comm t (T:ℤ),← one_mul (T:ℤ),continued_add,continued_add,orthogonal_dot]
  have e := shift_sum h p k
  simp only [f,show ∀ s : Fin T, (s.val:ℤ)+k+(m-k) = s.val+m from fun _ => by omega] at e
  exact e

end Cells

end KSVacuum.Weak.Gaussian
