import KSVacuum.CoverKernelResidual

/-!
# Pairing parent times with their parity on an even ring
-/

noncomputable section
open Real Finset MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Weak.Gaussian

open Haar Haar.Forest Haar.Forest.Rect Atlas
open Haar.Forest.Rect.Mesh
open scoped Quaternion ContDiff
namespace Cells


variable {n m l q : ℕ} [NeZero l]

def position (hl : l = q*2) (t : ZMod l) : Fin q :=
  ⟨t.val/2,by have := ZMod.val_lt t; omega⟩

omit [NeZero l] in
theorem same_cast (j : ℕ) (h : j ∣ j) (t : ZMod j) :
    ZMod.castHom h (ZMod j) t = t := by
  rw [ZMod.castHom_apply,ZMod.cast_id]

theorem lower_val (h : 2 ∣ l) (t : ZMod l) :
    (ZMod.castHom h (ZMod 2) t).val = t.val%2 := by
  have e : ZMod.castHom h (ZMod 2) t = (t.val : ZMod 2) := by
    rw [← map_natCast (ZMod.castHom h (ZMod 2)),ZMod.natCast_zmod_val]
  rw [e,ZMod.val_natCast]

theorem position_inj (hl : l = q*2) (h : 2 ∣ l) {t s : ZMod l}
    (a : ZMod.castHom h (ZMod 2) t = ZMod.castHom h (ZMod 2) s)
    (b : position hl t = position hl s) : t = s := by
  have u := congrArg ZMod.val a
  rw [lower_val,lower_val] at u
  have v : t.val/2 = s.val/2 := congrArg Fin.val b
  exact ZMod.val_injective _ (by omega)

theorem position_surj (hl : l = q*2) (h : 2 ∣ l) (t : ZMod 2) (j : Fin q) :
    ∃ s : ZMod l, ZMod.castHom h (ZMod 2) s = t ∧ position hl s = j := by
  have a := ZMod.val_lt t
  let s : ZMod l := ((t.val + 2*j.val : ℕ) : ZMod l)
  have b : s.val = t.val + 2*j.val := by
    rw [show s = _ from rfl,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  refine ⟨s,?_,?_⟩
  · apply ZMod.val_injective
    rw [lower_val,b]
    omega
  · apply Fin.ext
    change s.val/2 = j.val
    omega

variable (h : ParentTiling n m 2 n m l)

omit [NeZero l] in
theorem projected_vertex (v : Vert n m l) :
    h.vertex v = (v.1,v.2.1,ZMod.castHom h.time (ZMod 2) v.2.2) := by
  simp only [ParentTiling.vertex,same_cast]

end Cells

end KSVacuum.Weak.Gaussian
