import KSVacuum.RegularUpperChessOrientation
import KSVacuum.CoverKernelReflectUniform

/-!
# Grouping a cyclic row into double cells with either choice of first cut
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace MicroSlice.Tile.Local

variable {A B C a b c k N M T n m l : ℕ}

def doubled (a : ℕ) := 2*a+1

theorem doubled_eq (a : ℕ) : doubled a + 1 = 2*(a+1) := by unfold doubled; omega

def halfOffset (a : ℕ) (r : Bool) : ℕ := if r then a+1 else 0

theorem half_fit (a : ℕ) (r : Bool) : halfOffset a r + a ≤ doubled a := by
  cases r <;> simp only [halfOffset,doubled,Bool.false_eq_true,↓reduceIte] <;> omega

def Packed (D : Cut N (2*(2*m)) (fun _ => a)) (E : Cut N (2*m) (fun _ => doubled a))
    (r : Bool) :=
  ∀ i : ZMod (2*m), ∀ b : Bool, ∃ j,
    D.point j = E.point i + ↑(halfOffset a b) ∧ sign j = (b ^^ r)

namespace Packed

variable [NeZero m]

omit [NeZero m] in
theorem parity (i : ℕ) (b r : Bool) :
    sign (↑(2*i + b.toNat + r.toNat) : ZMod (2*(2*m))) = (b ^^ r) := by
  simp only [sign,Nat.even_iff,ZMod.val_natCast,Nat.mod_mod_of_dvd _
    (dvd_mul_right 2 (2*m))]
  cases b <;> cases r <;> simp [Bool.toNat]
  omega

variable [NeZero N]

theorem uniform (o : ZMod N) (r : Bool)
    (h : N = 2*(2*m)*(a+1)) (g : N = 2*m*(doubled a+1)) :
    Packed (Cut.uniform o h) (Cut.uniform (o + ↑(halfOffset a r)) g) r := by
  intro i b
  let d := 2*i.val+b.toNat+r.toNat
  let j : ZMod (2*(2*m)) := ↑d
  refine ⟨j,?_,parity i.val b r⟩
  have p : (↑(j.val*(a+1)) : ZMod N) = ↑(d*(a+1)) := by
    rw [ZMod.natCast_eq_natCast_iff,h]
    change (↑d : ZMod (2*(2*m))).val*(a+1) ≡ d*(a+1) [MOD 2*(2*m)*(a+1)]
    rw [ZMod.val_natCast]
    exact (Nat.mod_modEq ..).mul_right' _
  rw [Cut.uniform_point,Cut.uniform_point,p,doubled_eq]
  have u (t : Bool) : halfOffset a t = t.toNat*(a+1) := by cases t <;> simp [halfOffset]
  rw [u,u,add_assoc,add_assoc,← Nat.cast_add,← Nat.cast_add]
  unfold d
  congr 2
  ring

end Packed

end MicroSlice.Tile.Local

end KSVacuum.Haar.Forest.Rect.Mesh
