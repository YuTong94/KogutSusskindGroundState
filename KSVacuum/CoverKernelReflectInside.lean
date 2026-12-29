import KSVacuum.RegularUpperChessGeometry
import KSVacuum.CoverKernelReflectOffsets

/-!
# Disjoint reflected copies of the earlier tile inside larger blocks
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

namespace Tile

def innerOffset (q b r : ℕ) (f : Bool) : ℕ := if f then q-b-r else r

variable {N J q : ℕ} (D : Cut N J (fun _ => q)) (b r : ℕ) (f : ZMod J → Bool)
  (hr : r+b ≤ q)

include hr in
theorem inner_bound (u : Bool) : innerOffset q b r u + b ≤ q := by
  unfold innerOffset
  split <;> omega

include hr in
theorem inner_disjoint : Function.Injective (fun p : ZMod J × Fin (b+1) =>
    D.point p.1 + ↑(innerOffset q b r (f p.1)) + ↑p.2.val) := by
  let u (i : ZMod J) (j : Fin (b+1)) : Fin (q+1) :=
    ⟨innerOffset q b r (f i) + j.val,by
      have := inner_bound b r hr (f i)
      omega⟩
  have a (i : ZMod J) (j : Fin (b+1)) :
      D.point i + ↑(u i j).val = D.point i + ↑(innerOffset q b r (f i)) + ↑j.val := by
    simp only [u,Nat.cast_add,add_assoc]
  rintro ⟨i,t⟩ ⟨j,s⟩ e
  have v : (⟨i,u i t⟩ : Σ _ : ZMod J, Fin (q+1)) = ⟨j,u j s⟩ :=
    D.cover.injective ((a i t).trans (e.trans (a j s).symm))
  have l : i = j := congrArg Sigma.fst v
  subst j
  have k : (u i t).val = (u i s).val :=
    congrArg (fun z : Σ _ : ZMod J, Fin (q+1) => z.2.val) v
  exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel k))

def innerFamily (hr : r+b ≤ q) : Family (ZMod J) N b where
  start i := D.point i + ↑(innerOffset q b r (f i))
  facing := f
  disjoint := inner_disjoint D b r f hr

theorem inner_start (i : ZMod J) :
    (innerFamily D b r f hr).start i =
      D.point i + ↑(if f i then q-b-r else r) := rfl

end Tile

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
