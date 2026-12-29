import KSVacuum.EllipticPeriodicShift

/-!
# Reindexing a readback and its outgoing edges at a translated source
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
variable {r o : ℕ} [NeZero o] (J : Readback r L o)

def observe (z : Site L) : Readback r L o where
  root j := J.root j + z
  get a b := (J.get a b).comp (gather {z})
  support a b j := support_shift (J.support a b j) z
  east b v := by
    rw [comp_apply,comp_apply,← gather_diff _ _ (by decide : (0:Fin 3) ≠ 2),J.east]
  north b v := by
    rw [comp_apply,comp_apply,← gather_diff _ _ (by decide : (1:Fin 3) ≠ 2),J.north]

theorem clock_cast (τ : ℤ) : clock (τ : Fin T) = -(τ:ZMod T) := by
  simpa only [Int.cast_neg,neg_neg] using (clock_int (T := T) (-τ))

theorem clock_add (d : Fin T) (τ : ℤ) : clock (d+(τ:Fin T)) + (τ:ZMod T) = clock d := by
  have a := clock_cast (T := T) (d.val+τ)
  have b := clock_cast (T := T) d.val
  rw [Int.cast_add,Int.cast_add,Int.cast_natCast,Int.cast_natCast,Fin.cast_val_eq_self] at a
  rw [Int.cast_natCast,Int.cast_natCast,Fin.cast_val_eq_self] at b
  rw [a,b]
  abel

def knotPair (g f : AxisMap k) (L : ℕ) (x y : ℤ) : Site L := (g.t x,f.t y)

omit [NeZero N] [NeZero M] in
theorem reindex (Y : VectorField (Rect T N M) 2) (d : Fin T) (τ x y : ℤ)
    (g f : AxisMap k) (c : ℝ) :
    Related {-(knotPair g f L x y)} (track h q k c Y d)
      (track h q k c (reposition (base g f τ x y) Y) (d+(τ:Fin T))) := by
  intro i
  apply PiLp.ext
  intro z
  rw [gather_at,sum_singleton]
  change Y i (clock d,projection h q z) =
    Y i (clock (d+(τ:Fin T))+(τ:ZMod T),projection h q (z+ -knotPair g f L x y)+((g.t x:ZMod N),(f.t y:ZMod M)))
  rw [clock_add,map_add,map_neg,knotPair,project_int,neg_add_cancel_right]

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
