import KSVacuum.WeakGaussianLabels
import KSVacuum.VarianceSymmetryProjection

/-!
# Pair indices on the lifted time axis
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Haar Haar.Forest Haar.Forest.Rect Atlas
open Haar.Forest.Rect.Mesh
open scoped Quaternion ContDiff
namespace Cells


variable {q l : ℕ} [NeZero l] (hl : l = q*2) (hq : 0 < q)

theorem position_residue (t : ℤ) :
    position hl (t : ZMod l) = residue hq (t/2) := by
  have a := ZMod.val_lt (t : ZMod l)
  have b : t = ((t : ZMod l).val:ℤ) + (t / l * (q:ℤ)) * 2 := by
    rw [ZMod.val_intCast,mul_assoc,show (q:ℤ)*2 = l by omega]
    exact (Int.emod_add_ediv_mul t l).symm
  apply Fin.ext
  suffices r : ((residue hq (t/2)).val:ℤ) = ((t : ZMod l).val:ℤ)/2 by
    unfold position
    simp only
    omega
  rw [residue_cast]
  conv_lhs => lhs; lhs; rw [b]
  rw [Int.add_mul_ediv_right _ _ (by decide : (2:ℤ) ≠ 0),Int.add_mul_emod_self_right,
    Int.emod_eq_of_lt (by omega) (by omega)]

omit [NeZero l] in
theorem residue_zmod (t : ℤ) :
    ((residue hq t).val:ZMod q) = (t:ZMod q) := by
  let : NeZero q := ⟨hq.ne'⟩
  apply ZMod.val_injective
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (residue hq t).isLt]
  exact_mod_cast (residue_cast hq t).trans (ZMod.val_intCast t).symm

omit [NeZero l] in
theorem residue_window (u : 8 < q) {t a b : ℤ}
    (x : t-4 ≤ a ∧ a ≤ t+4) (y : t-4 ≤ b ∧ b ≤ t+4)
    (e : residue hq a = residue hq b) : a = b := by
  apply cast_box (L:=4) (N:=q) u x y
  rw [← residue_zmod hq,← residue_zmod hq b,e]

end Cells

end KSVacuum.Weak.Gaussian
