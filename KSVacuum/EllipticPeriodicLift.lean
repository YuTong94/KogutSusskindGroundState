import KSVacuum.EllipticPeriodicSuperpose

/-!
# Lift of a rectangular minimizer to the chosen square for interpolation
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

omit [NeZero N] [NeZero M]

def liftSquare (X : VectorField (Rect T N M) 2) : VectorField (Rect T L L) 2 :=
  fun i => ⟨fun v => X i (project h q v),Memℓp.of_summable (expo 2) (hasSum_fintype _).summable⟩

theorem liftSquare_at (X : VectorField (Rect T N M) 2) (i : Fin 3) (v : Rect T L L) :
    liftSquare h q X i v = X i (project h q v) := rfl

theorem liftSquare_sub (X Y : VectorField (Rect T N M) 2) :
    liftSquare h q (X-Y) = liftSquare h q X - liftSquare h q Y := rfl

theorem history_related {U : Coeff} (r : Summable U) (k : ℕ) (c : ℝ) (d : Fin T) :
    Related (copies h q)
      (history k c (liftSquare h q (periodicField T N M r)) d)
      (history k c (periodicField T L L r) d) := by
  intro i
  apply PiLp.ext
  intro z
  rw [gather_at]
  exact copies_sum h q (pack r i) (clock d,z)

theorem square_mag {U : Coeff} (r : Summable U) (k : ℕ) (c t : ℝ) (d : Fin T) :
    let A := history k c (liftSquare h q (periodicField T N M r))
    let S := history k c (periodicField T L L r)
    Elliptic.magnetic k c t (A d) (A (d-1)) =
      gather (copies h q) (Elliptic.magnetic k c t (S d) (S (d-1))) :=
  (history_related h q r k c d).mag (history_related h q r k c (d-1)) k c t

theorem square_speed {U : Coeff} (r : Summable U) (k : ℕ) (c t : ℝ) (d : Fin T) (p : a ≠ 2) :
    let A := history k c (liftSquare h q (periodicField T N M r))
    let S := history k c (periodicField T L L r)
    slabVelocity k c t a (A d) (A (d-1)) =
      gather (copies h q) (slabVelocity k c t a (S d) (S (d-1))) :=
  (history_related h q r k c d).speed (history_related h q r k c (d-1)) k c t p

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
