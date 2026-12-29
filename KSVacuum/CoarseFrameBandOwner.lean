import KSVacuum.CoarseFrameBandRead
import KSVacuum.RectLocalProjection
import KSVacuum.RectHessianDistance

/-!
# The time partition sends both observation planes to their respective parent planes
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.Band

variable {k n m l r R N M T : ℕ}

theorem base_center [NeZero l] (P : Partition k T l) (s : ∀ τ, P.axis.t τ = τ*k)
    (sz : T = l*k) (a : Bool) : P.base (center l a) = center T a := by
  have half : T/2 = l/2*k := by
    have h := P.even
    obtain ⟨u,q⟩ := h
    rw [sz,q,mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  cases a with
  | false => simpa [center,s] using P.base_cast 0
  | true =>
    have h := P.base_cast ((l/2:ℕ):ℤ)
    rw [s,Int.cast_natCast,Int.cast_mul,Int.cast_natCast,Int.cast_natCast] at h
    change P.base (↑(l/2:ℕ)) = (↑(T/2:ℕ))
    rw [half,Nat.cast_mul]
    exact h

theorem owner_center [NeZero T] [NeZero l] (P : Partition k T l) (s : ∀ τ, P.axis.t τ = τ*k)
    (sz : T = l*k) (a : Bool) : P.owner (center T a) = center l a := by
  rw [← base_center P s sz a]
  exact (P.at_base _).1

theorem owner_read [NeZero N] [NeZero M] [NeZero T] [NeZero l] (P : Mesh k N M T n m l)
    (s : ∀ τ, P.time.axis.t τ = τ*k) (sz : T = l*k) (a : Bool) (i : Index N M r) :
    Around (r/k+1) (center l a) (P.parentCell (read N M T r a i).1).2.2 := by
  rw [← owner_center P.time s sz a]
  apply P.time.compress (read_time a i)
  have u := P.time.large
  have h := Nat.mod_add_div r k
  have b := Nat.mod_lt r (by omega : 0 < k)
  rw [mul_add,mul_one]
  omega

theorem agree {A : Type} {B C : Edge n m l → A} {v : Vert n m l}
    {a : Bool} {D : ℕ} (u : B ∘ read n m l R a = C ∘ read n m l R a)
    (h : Around r (center l a) v.2.2) (q : r+D ≤ R) : Agree v D B C := by
  intro e x
  obtain ⟨i,rfl⟩ := (range_iff a e).mpr ((h.trans x.time).mono q)
  exact congrFun u i

end KSVacuum.Haar.Forest.Rect.Mesh.Band
