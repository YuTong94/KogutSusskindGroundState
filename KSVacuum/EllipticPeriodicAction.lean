import KSVacuum.EllipticPeriodicMultiplicity
import KSVacuum.EllipticNull
import KSVacuum.EllipticAction

/-!
# Exact action on a rectangular torus and independence from the square lift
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

theorem lift_work (X Y : VectorField (Rect T N M) 2) :
    Energy.work (liftSquare h q X) (liftSquare h q Y) =
      ((copies h q).card:ℂ) * Energy.work X Y := by
  simp only [Energy.work,lp.inner_eq_tsum,tsum_fintype,liftSquare_at]
  rw [mul_sum]
  exact sum_congr rfl fun i _ => sum_copies h q (fun v => ⟪X i v,Y i v⟫_ℂ)

abbrev track (k : ℕ) (c : ℝ) (X : VectorField (Rect T N M) 2) :=
  history k c (liftSquare h q X)

theorem track_energy (k : ℕ) (hc : 0 < c) (X : VectorField (Rect T N M) 2) :
    Elliptic.energy k c (track h q k c X) = ((copies h q).card:ℝ) * rectAction k c X := by
  rw [track,history_action _ _ hc,rectAction,rectAction,Energy.action,Energy.action,
    operator_lift h q k hc,lift_work,← Complex.ofReal_natCast,Complex.re_ofReal_mul]
  ring

omit [NeZero N] [NeZero M] in
theorem track_sub (k : ℕ) (c : ℝ) (X Y : VectorField (Rect T N M) 2) :
    track h q k c (X-Y) = track h q k c X - track h q k c Y := by
  funext d
  simp only [track,history,liftSquare_sub,operator_sub,Pi.sub_apply]
  rfl

theorem same_track (hc : 0 < c) (e : EqualFaces (rectFrame T N M) k X Y) :
    SameCurvature k c (track h q k c X) (track h q k c Y) := by
  apply same_of_zero hc
  rw [← track_sub,track_energy h q _ hc,rectAction,Energy.action,Energy.diagonal,
    x_sub,y_sub,magnetic_sub,e.1,e.2.1,e.2.2]
  simp

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
