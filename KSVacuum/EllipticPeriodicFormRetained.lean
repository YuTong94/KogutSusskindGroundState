import KSVacuum.EllipticPeriodicFormFiltered
import KSVacuum.EllipticBlockOptimal

/-!
# One-step sampling and the history of a rectangular compression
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

variable {p r : ℕ} {u v : AxisMap r} {e w : AxisMap p}
  (hx : Cascade g u e) (hy : Cascade f v w)
  (i : Fin 3) (x y τ : ℤ)
open Blocking
variable [NeZero p] (h : N ∣ L) (q : M ∣ L)
  (J : VectorField (Rect (T*p) N M) 2) (t : Fin T)
  (F : Data (T*p) m l) (z : Site L)
  (lev : Level k r (p:ℝ)⁻¹) (hc : 0 < c)

include hx hy in
theorem combined (j : rectRead u v J = prescribed F) :
    rectRead g f (shrink p J) = upper e w F := by
  rw [rectRead,trim_inflate,compose_read hx hy,trim_read]
  change read e w (trim p (rectRead u v J)) = _
  rw [j,upper,rectRead,trim_inflate]
  rfl

omit [NeZero N] [NeZero M] in
theorem pull_value (X : VectorField (Rect T N M) 2) (k : ℕ) (c : ℝ) (j b : ZMod L) :
    node L (component i L (forward (track h q k c X) t)) j b =
      X i (ZMod.finEquiv T t,projection h q (j,b)) := by
  change X i (clock (-t),projection h q (j,b)) = _
  have a : clock (-t) = ZMod.finEquiv T t := by
    have b := clock_int (T := T) (t.val:ℤ)
    simpa only [Int.cast_natCast,Fin.cast_val_eq_self] using b.trans
      (by rw [Int.cast_natCast,← map_natCast (ZMod.finEquiv T),Fin.cast_val_eq_self] :
        ((t.val:ℤ):ZMod T) = ZMod.finEquiv T t)
  rw [a]

theorem shrink_field (k r : ℕ) (c : ℝ) :
    forward (track h q k c (shrink p J)) t =
      forward (compress p (track h q r c J)) t := by
  apply field_ext
  intro i
  apply (node L).injective
  funext j b
  rw [pull_value,shrink_at,compress]
  by_cases e : i = 2
  · subst i
    rw [pack_time,meanTime,map_smul,map_sum]
    simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul,pull_value,↓reduceIte]
  rw [pack_space _ _ e,pull_value,ite_eq_right e]

theorem shrink_action (k r : ℕ) (c : ℝ) :
    energy k c (compress p (track h q r c J)) = energy k c (track h q k c (shrink p J)) := by
  apply energy_congr
  intro t
  simpa only [forward,neg_neg] using (shrink_field h q J (-t) k r c).symm

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
