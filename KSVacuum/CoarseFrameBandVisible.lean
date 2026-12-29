import KSVacuum.CoarseFrameBandPins
import KSVacuum.RectFiberRange

/-!
# Dependence of a whole child readout on its parent band, scalar pins and forest gauges
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.Band

open Atlas
variable {k n m l r R N M T : ℕ}
  [NeZero N] [NeZero M] [NeZero T] [NeZero n] [NeZero m] [NeZero l]
  (P : Mesh k N M T n m l) (w : Window k)
variable {d : ℕ} {B C : Edge n m l → GroupQ} {x y : P.Scalar → ℝ}
  {H J : P.Internal → GroupQ} {a : Bool}

def visible (r : ℕ) (a : Bool) (i : P.Internal) : Prop :=
  Around (r+1) (center T a) i.val.2.2

theorem visible_apart (sz : T = l*k) (g : Room k T l r R d)
    {i : P.Internal} (b : visible P r true i) : ¬ visible P r false i := by
  intro h
  have e : 2 ∣ T := by rw [sz]; exact dvd_mul_of_dvd_left P.time.even k
  have f := g.child
  have q := FixedStop.apart e (by omega : 20*0 < T)
    (h.mono (by omega)) (b.mono (by omega))
  exact q (.refl _)

theorem extend_eq (h : ∀ i, visible P r a i → H i = J i)
    {v : Vert N M T} (f : Around (r+1) (center T a) v.2.2) :
    P.forest.extend H v = P.forest.extend J v := by
  unfold Forest.Tree.extend
  split
  · exact h _ f
  rfl

theorem reconstruct_eq (s : ∀ τ, P.time.axis.t τ = τ*k) (sz : T = l*k)
    (g : Room k T l r R d) (u : B ∘ read n m l R a = C ∘ read n m l R a)
    (v : ∀ i, marked P r a i → x i = y i) (h : ∀ i, visible P r a i → H i = J i) :
    field P w B (x,H) ∘ read N M T r a = field P w C (y,J) ∘ read N M T r a := by
  funext i
  let e := read N M T r a i
  have f := g.room
  have t := owner_read P s sz a i
  have j : Agree (P.parentCell e.1) 9 B C := agree u t (by omega)
  have m : P.Same (P.parentCell e.1) 5 (P.bundle x) (P.bundle y) := by
    intro z b
    funext l
    exact v (z,l) ((t.trans b.time).mono (by omega))
  have o := P.fields_local w e j m
  have b : Around r (center T a) e.1.2.2 := read_time a i
  have f₀ := extend_eq P h (v := e.1) (b.mono (by omega))
  have f₁ := extend_eq P h (v := tip e) (b.trans (near_tip e).time)
  change P.fiber H w.star P.pivot P.origin (B,P.bundle x) e =
    P.fiber J w.star P.pivot P.origin (C,P.bundle y) e
  rw [from_fields,from_fields,changeFrame,changeFrame,o,f₀,f₁]

end KSVacuum.Haar.Forest.Rect.Mesh.Band
