import KSVacuum.CoverKernelReflectCuts

/-!
# Equal cuts with arbitrary origin and any cyclic count
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

namespace Cut

variable {T J w : ℕ} [NeZero T] [NeZero J] (o : ZMod T) (e : T = J*(w+1))

def uniform (o : ZMod T) (e : T = J*(w+1)) : Cut T J (fun _ => w) where
  point i := o + ↑(i.val*(w+1))
  advance := by
    intro i
    rw [add_assoc,← Nat.cast_add,← Nat.succ_mul]
    apply congrArg (o + ·)
    rw [ZMod.natCast_eq_natCast_iff,e,
      show i+1 = (↑(i.val+1) : ZMod J) by rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val],
      ZMod.val_natCast]
    exact (Nat.mod_modEq (i.val+1) J).mul_right' (w+1)
  cover := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,?_⟩
    · intro x
      let v := x-o
      have r : v.val/(w+1) < J := (Nat.div_lt_iff_lt_mul (Nat.succ_pos w)).mpr
        (v.val_lt.trans_eq e)
      refine ⟨⟨↑(v.val/(w+1)),⟨v.val%(w+1),Nat.mod_lt _ (Nat.succ_pos w)⟩⟩,?_⟩
      change o + ↑((↑(v.val/(w+1)) : ZMod J).val*(w+1)) + ↑(v.val%(w+1)) = x
      rw [ZMod.val_natCast_of_lt r,add_assoc,← Nat.cast_add,Nat.div_add_mod',
        ZMod.natCast_zmod_val]
      change o + (x-o) = x
      abel
    simp only [Fintype.card_sigma,Fintype.card_fin,sum_const,card_univ,ZMod.card,
      smul_eq_mul,e]

theorem uniform_point (i : ZMod J) :
    (uniform o e).point i = o + ↑(i.val*(w+1)) := rfl

end Cut

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
