import KSVacuum.EllipticPeriodicFormClock

/-!
# The actual addresses on the integer cover for a rectangular compression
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
variable {h : N ∣ L} {q : M ∣ L} {A : RectPath h q k c Y}
  [NeZero m] [NeZero l] {W : VectorField (Rect T m l) 2}
namespace Forms

variable {p r : ℕ} [NeZero p]
open Blocking
variable (J : VectorField (Rect (T*p) N M) 2) (t : Fin T) (z : ZMod N × ZMod M)
variable (u v : AxisMap p) (F : Data (T*p) N M)

theorem address_int (τ : ℤ) (j : ℕ) :
    ZMod.finEquiv (T*p) (address p (τ:Fin T) j) = (τ*p:ℤ) + (j:ZMod (T*p)) := by
  have h : ((τ:Fin T).val:ℤ) = τ%T := by
    rw [Fin.val_intCast,Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne T))]
  rw [address,map_natCast,Nat.cast_add,Nat.cast_mul,← Int.cast_natCast (R := ZMod (T*p)) (τ:Fin T).val,
    h,Int.emod_def,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_mul,Int.cast_natCast]
  have z : (T:ZMod (T*p))*p = 0 := by rw [← Nat.cast_mul,ZMod.natCast_self]
  linear_combination - (↑(τ / (T:ℤ)) : ZMod (T*p)) * z

theorem shrink_on (τ : ℤ) (i : Fin 3) (x y : ℤ) :
    inflate (Energy.quotient T N M) (shrink p J) (τ,i,x,y) =
      if i = 2 then (p:ℂ)⁻¹ * ∑ j ∈ range p, J i (((τ*p:ℤ):ZMod (T*p))+j,x,y)
      else J i ((τ*p:ℤ),x,y) := by
  change shrink p J i (τ,(x:ZMod N),(y:ZMod M)) = _
  have a := shrink_at J (τ:Fin T) ((x:ZMod N),(y:ZMod M)) i
  simpa only [map_intCast,address_int,Nat.cast_zero,add_zero] using a

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
