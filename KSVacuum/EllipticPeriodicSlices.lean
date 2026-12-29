import KSVacuum.EllipticPeriodicTrace

/-!
# The time history of the boundary minimizer on a square lift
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
variable {X Y : VectorField (Rect T N N) 2}

def clock (d : Fin T) : ZMod T := -(d.val : ZMod T)

theorem clock_int (t : ℤ) : clock (-(t:Fin T)) = t := by
  rw [clock,← Int.cast_neg,Fin.val_intCast,← ZMod.val_intCast,Int.toNat_natCast,
    ZMod.natCast_zmod_val,Int.cast_neg,neg_neg]

theorem clock_dist (d : Fin T) : (clock d).valMinAbs.natAbs = timeDistance d := by
  rw [clock,ZMod.natAbs_valMinAbs_neg,ZMod.valMinAbs_natAbs_eq_min,
    ZMod.val_natCast,Nat.mod_eq_of_lt d.isLt]
  rfl

def fields (X : VectorField (Rect T N N) 2) (d : Fin T) : Fields N :=
  WithLp.toLp 2 (fun z => X z.1 (clock d,z.2))

def history (k : ℕ) (c : ℝ) (X : VectorField (Rect T N N) 2) (d : Fin T) : Slice N :=
  ⟨fields X d,fields (operator (rectFrame T N N) k c X) d⟩

omit [NeZero N] in
theorem repeated (X : VectorField (Rect T N N) 2) :
    repeatField (fields X) = inflate (Energy.quotient T N N) X := by
  funext ⟨t,i,x,y⟩
  change X i (clock (-(t:Fin T)),x,y) = _
  rw [clock_int]
  rfl

omit [NeZero N] in
theorem equations (X : VectorField (Rect T N N) 2) (k : ℕ) (hc : 0 < c) :
    Equations k c (history k c X) := by
  change Exhaustion.elastic k c (repeatField (fields X)) =
    repeatField (fields (operator (rectFrame T N N) k c X))
  rw [repeated,repeated]
  exact (inflated_operator (Energy.quotient T N N) X k hc).symm

theorem stationary (X : VectorField (Rect T N N) 2) (k : ℕ) (hc : 0 < c) :
    Stationary k c (history k c X) :=
  ⟨div hc (equations X k hc),fun d _ p => space hc (equations X k hc) d p⟩

theorem velocity_formula (w : Stationary k c S) (hc : 0 < c) (d : Fin T)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (p : a ≠ 2) :
    electric k c t a (S (d+1)) (S d) (S (d-1)) (S (d-1-1)) =
      slabVelocity k c t a (S d) (S (d-1)) := by
  have v := temporal (w.divergence (d+1)) p
  have z := w.spatial (d-1) a p
  rw [add_sub_cancel_right] at v
  rw [sub_add_cancel] at z
  exact electric_eq hc ht v (temporal (w.divergence d) p)
    (temporal (w.divergence (d-1)) p) (w.spatial d a p) z

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
