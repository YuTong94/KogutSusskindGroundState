import KSVacuum.EllipticPeriodicRebase

/-!
# Boundary and continuous minima at an arbitrary oriented output link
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

def pulseAt (a : Fin 3) (v : Rect T m l) : Coeff :=
  fun z => if z.2.1 = a ∧ Energy.quotient T m l (z.1,z.2.2) = v then 1 else 0

def atLink (T m l : ℕ) (a : Fin 3) (τ x y : ℤ) :=
  pulseAt a (Energy.quotient T m l (τ,x,y))

omit [NeZero T] in
theorem atLink_shift (z : Index) :
    atLink T m l a τ x y (Energy.offset (τ,x,y) z) = pointPulse T m l a z := by
  change (if z.2.1 = a ∧ Energy.quotient T m l ((z.1,z.2.2)+(τ,x,y)) =
    Energy.quotient T m l (τ,x,y) then (1:ℂ) else 0) = _
  rw [map_add]
  simp [pointPulse]

omit [NeZero T] [NeZero N] [NeZero M] in
theorem centered_iff (w : Based g g' x) (u : Based f f' y) :
    rectRead g' f' (reposition (base g f τ x y) Y) = pointPulse T m l a ↔
      rectRead g f Y = atLink T m l a τ x y := by
  constructor
  · intro e
    funext z
    have b := congrFun e (Energy.offset (-(τ,x,y)) z)
    rw [w.constraint u,← atLink_shift (τ := τ) (x := x) (y := y)] at b
    simpa only [Energy.offset,Prod.fst_neg,Prod.snd_neg,neg_add_cancel_right,Prod.mk.eta] using b
  intro e
  funext z
  rw [w.constraint u,e,atLink_shift]

theorem Solves.recenter (w : Based g g' x) (u : Based f f' y) (hc : 0 < c)
    (v : Solves g f (atLink T m l a τ x y) A) :
    Least g' f' m l a (canonical h q k c (reposition (base g f τ x y) Y)) := by
  refine ⟨(centered_iff w u).mpr v.1,fun Z D b => ?_⟩
  have t : rectRead g f (reposition (-(base g f τ x y)) Z) = atLink T m l a τ x y :=
    (centered_iff w u).mp (by rw [undo]; exact b)
  have e := v.lower hc _ t
  rw [rectAction,rectAction,moved_action _ _ hc] at e
  rw [canonical,arc_value h q hc,rectAction,moved_action _ _ hc]
  exact e.trans (D.lower hc)

theorem solve_at (w : Based g g' x) (u : Based f f' y) (hc : 0 < c)
    (v : Energy.Minimizes g' f' m l c a X) (τ : ℤ) :
    Solves g f (atLink T m l a τ x y) (canonical h q k c (reposition (-(base g f τ x y)) X)) := by
  refine ⟨(centered_iff w u).mp (by rw [undo]; exact v.1),fun Z D b => ?_⟩
  have e := (v.2 _ ((centered_iff w u).mpr b)).1
  rw [rectAction,rectAction,moved_action _ _ hc] at e
  rw [canonical,arc_value h q hc,rectAction,moved_action _ _ hc]
  exact e.trans (D.lower hc)

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
