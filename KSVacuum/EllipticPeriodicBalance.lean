import KSVacuum.EllipticCoverEnergySource

/-!
# Recovering the two stationary equations from the elastic operator on a square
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

def Equations (k : ℕ) (c : ℝ) (S : Fin T → Slice N) :=
  Exhaustion.elastic k c (Exhaustion.extend S) = repeatField (fun j => (S j).force)

omit [NeZero N] in
theorem time_rep (d : Fin T) : -((-d.val:ℤ):Fin T) = d := by
  rw [Int.cast_neg,Int.cast_natCast,neg_neg]
  simp

omit [NeZero N] in
theorem periodic_inj : Function.Injective (Walk.periodic (N := N)) := by
  intro u v h
  apply PiLp.ext
  rintro ⟨x,y⟩
  simpa [Walk.periodic,ZMod.coe_valMinAbs] using
    congrFun (congrFun h x.valMinAbs) y.valMinAbs

omit [NeZero N] in
theorem separated (hc : 0 < c) (w : Equations k c S) (t x y : ℤ) (a : Fin 3) :
    (if a = 2 then -normal k (Exhaustion.extend S) t x y else tangential k c (Exhaustion.extend S) t a x y) =
    (c:ℂ) * (S (-(t:Fin T))).force (a,x,y) := by
  rw [mul_comm]
  exact (div_eq_iff (show (c:ℂ) ≠ 0 by exact_mod_cast hc.ne')).mp (congrFun w (t,a,x,y))

theorem div (hc : 0 < c) (w : Equations k c S) (d : Fin T) :
    Divergence k c (S d) (S (d-1)) := by
  apply periodic_inj
  funext x y
  have h := separated hc w (-d.val) x y 2
  simp only [ite_true,periodic_normal,time_rep] at h
  rw [neg_smul]
  exact neg_eq_iff_eq_neg.mp h

theorem space (hc : 0 < c) (w : Equations k c S) (d : Fin T) (p : a ≠ 2) :
    Spatial k c a (S (d+1)) (S d) (S (d-1)) := by
  apply periodic_inj
  funext x y
  have h := separated hc w (-d.val) x y a
  rw [ite_eq_right p,tangential,periodic_flux _ p,periodic_flux _ p,
    periodic_stress _ hc,periodic_spin p,Int.cast_sub,Int.cast_one,
    show ∀ x : Fin T, -(x-1) = -x+1 from fun x => by abel,
    add_sub_cancel_right,periodic_sub,periodic_add,time_rep] at h
  exact h.symm

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
