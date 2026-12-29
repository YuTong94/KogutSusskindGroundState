import KSVacuum.CoverKernelReflectCongruence
import KSVacuum.CoverKernelReflectInside

/-!
# Reflected exceptional intervals return to one earlier tiling
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Classical ENNReal Quaternion InnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
open Physical.PW.Micro
open Function (uncurry)

namespace Tile

variable {N J L q b h r : ℕ} (D : Cut N J (fun _ => q)) (E : Cut N L (fun _ => b))

theorem inner_shift (a : b+1 = 2*h) (d : b+1 ∣ q+1) (hr : r+b ≤ q)
    (v : (h : ZMod N) ∣ ↑r) (u : Bool) :
    (↑(b+1) : ZMod N) ∣ ↑(innerOffset q b r u) - ↑r := by
  cases u
  · change (↑(b+1) : ZMod N) ∣ ↑r - ↑r
    rw [sub_self]
    exact dvd_zero _
  change (↑(b+1) : ZMod N) ∣ ↑(q-b-r) - ↑r
  have z : (↑(q-b-r) : ZMod N) - ↑r = ↑(q+1) - ↑(b+1) - 2*(↑r : ZMod N) := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_succ,Nat.cast_succ]
    ring
  have p : (↑(b+1) : ZMod N) ∣ ↑(q+1) := by
    obtain ⟨k,t⟩ := d
    exact ⟨↑k,by rw [t,Nat.cast_mul]⟩
  rw [z]
  apply dvd_sub (dvd_sub p (dvd_refl _))
  rw [a,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_dvd_mul_left _ v

variable [NeZero N] [NeZero J] [NeZero L]
  (a : b+1 = 2*h) (d : b+1 ∣ q+1) (hr : r+b ≤ q)
  (p : (h : ZMod N) ∣ D.point 0) (s : (h : ZMod N) ∣ E.point 0)
  {i : ZMod J} {j : ZMod L} (z : D.point i + ↑r = E.point j)

include a d p s z

theorem inner_point (f : ZMod J → Bool) (k : ZMod J) :
    ∃ v, E.point v = (innerFamily D b r f hr).start k := by
  have t : h ∣ b+1 := by rw [a]; exact dvd_mul_left _ _
  have u : (h : ZMod N) ∣ ↑r := by
    have H := dvd_sub (E.all_multiple t s j) (D.all_multiple (t.trans d) p i)
    rwa [← z,add_sub_cancel_left] at H
  have l := inner_shift a d hr u (f k)
  have e := dvd_sub (D.coarser d k) (D.coarser d i)
  have y := dvd_add (dvd_add e l) (E.spacing_dvd j)
  apply E.find_point
  change (↑(b+1) : ZMod N) ∣ D.point k + ↑(innerOffset q b r (f k)) - E.point 0
  rw [← z] at y
  have e' : D.point k + ↑(innerOffset q b r (f k)) - E.point 0 =
      (D.point k - D.point 0 - (D.point i - D.point 0) +
      (↑(innerOffset q b r (f k)) - ↑r)) + (D.point i + ↑r - E.point 0) := by abel
  rw [e']
  exact y

theorem inner_embedding (f : ZMod J → Bool) :
    ∃ u : ZMod J ↪ ZMod L, ∀ k, (innerFamily D b r f hr).start k = E.point (u k) := by
  choose u w using inner_point D E a d hr p s z f
  have inj : Function.Injective u := by
    intro k l e
    have g := (w k).symm.trans ((congrArg E.point e).trans (w l))
    have b' : (k,(0 : Fin (b+1))) = (l,0) :=
      (innerFamily D b r f hr).disjoint (congrArg (fun x : ZMod N => x + (↑(0:ℕ) : ZMod N)) g)
    exact congrArg Prod.fst b'
  exact ⟨⟨u,inj⟩,fun k => (w k).symm⟩

end Tile

end KSVacuum.Haar.Forest.Rect.Mesh.MicroSlice
