import KSVacuum.VarianceSymmetryMeshes

/-!
# A parent period induces one constant translation on all child coordinates
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

variable {k N M T n m l N' M' T' n' m' l' : ℕ}
variable {P : Mesh k N M T n m l} {Q : Mesh k N' M' T' n' m' l'}


namespace MeshTiling
variable {a : Partition k N n} {b : Partition k N' n'}
variable [NeZero n] [NeZero n']
variable (u : b.axis = a.axis) (p : n ∣ n') {z : ZMod n'}
    (hz : ZMod.castHom p (ZMod n) z = 0)

include u hz

theorem length_add (v : ZMod n') : b.length (v+z) = b.length v := by
  rw [length u p,length u p,map_add,hz,add_zero]

theorem base_add (v : ZMod n') :
    b.base (v+z) = b.base v + (b.base z - b.base 0) := by
  have e (j : ℕ) :
      b.base ((j:ZMod n')+z) = b.base (j:ZMod n') + (b.base z - b.base 0) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,add_right_comm (j:ZMod n') 1 z,← b.cross,← b.cross,ih,
        length_add u p hz,add_right_comm]
  simpa only [ZMod.natCast_zmod_val] using e v.val

theorem owner_add [NeZero N'] (x : ZMod N') :
    b.owner (x+(b.base z-b.base 0)) = b.owner x+z := by
  have g : b.coord x < b.length (b.owner x+z) := by
    rw [length_add u p hz]
    exact b.below x
  have s := (b.decode (b.owner x+z) g).1
  rw [base_add u p hz,add_right_comm,b.reconstruct] at s
  exact s

end MeshTiling

end KSVacuum.Haar.Forest.Rect.Mesh
