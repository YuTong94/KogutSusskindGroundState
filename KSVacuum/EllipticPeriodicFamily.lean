import KSVacuum.EllipticPeriodicTranslate

/-!
# Unconditional translated pulse families for both kinds of grid
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open MeasureTheory Filter LinearMap
open scoped InnerProductSpace ComplexConjugate Topology
variable {n b d k N m L : ℕ} {i j : ℤ}
namespace PeriodicGrid

open Exhaustion
open Fin.CommRing
variable {T M l : ℕ} [NeZero N] [NeZero T]
  {B c α R t H : ℝ} {a : Fin 3} {S : Fin T → Slice N} {P Q U V : Slice N}
open Exhaustion.Energy
variable [NeZero M] [NeZero L] (h : N ∣ L) (q : M ∣ L)
variable {X Y : VectorField (Rect T N M) 2} {g f : AxisMap k}
variable {g' f' : AxisMap k} {x y τ : ℤ}
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}

structure Family (g f : AxisMap k) (m l N M : ℕ) [NeZero m] [NeZero l] [NeZero N] [NeZero M] (c B α : ℝ) : Prop where
  east : g.Regular m N
  north : f.Regular l M
  massX : ColumnMass g m N
  massY : ColumnMass f l M
  sources : ∀ (a : Fin 3) (x y : ℤ), ∃ g' f' : AxisMap k, Based g g' x ∧ Based f f' y ∧
    g'.Repeats m N ∧ f'.Repeats l M ∧ Nonempty (Response g' f' c B α a)

variable [NeZero m] [NeZero l] (hc : 0 < c) (e : scale c ≤ B) (u : Rate B α)
  (p : 2*α ≤ jointExponent B)

include hc e u p in
theorem unit_family : Family identityAxis identityAxis N M N M c B α :=
  ⟨identity_regular N,identity_regular M,identity_mass N,identity_mass M,fun a x y =>
    ⟨_,_,identity_based x,identity_based y,(identity_regular N).toRepeats,
      (identity_regular M).toRepeats,single_response hc e u p a⟩⟩

include hc e u p in
theorem pattern_family [NeZero b] (s r : Pattern n) (hb : 0 < b)
    (w : ∀ i : ℤ, s.p (i+b*m) = s.p i + N)
    (v : ∀ j : ℤ, r.p (j+b*l) = r.p j + M) :
    Family (s.axis hb) (r.axis hb) m l N M c B α :=
  ⟨s.regular hb w,r.regular hb v,pattern_mass s hb w,pattern_mass r hb v,fun a x y =>
    ⟨_,_,pattern_based s hb x,pattern_based r hb y,center_period s hb w (b*x),
      center_period r hb v (b*y),patterned_response s r hb hc e u p a (b*x) (b*y)⟩⟩

variable (fam : Family g f m l N M c B α)

include fam hc in
theorem Family.minimizer (h : N ∣ L) (q : M ∣ L) (T : ℕ) [NeZero T] (a : Fin 3) (τ x y : ℤ) :
    ∃ (X : VectorField (Rect T N M) 2) (A : RectPath h q k c X),
      Solves g f (atLink T m l a τ x y) A := by
  obtain ⟨g',f',d,z,r,s,⟨v⟩⟩ := fam.sources a x y
  exact ⟨_,_,solve_at d z hc (v.minimum r s hc) τ⟩

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
