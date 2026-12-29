import KSVacuum.EllipticPeriodicFormPartition

/-!
# Exact polarization and sum of the cell integrals on the rectangle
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

variable (h : N ∣ L) (q : M ∣ L) (g f : AxisMap k) (m l : ℕ) [NeZero m] [NeZero l]

theorem partition_pair (X Y : VectorField (Rect T N M) 2) (c : ℝ) (d : Fin T) :
    let S := track h q k c X
    let W := track h q k c Y
    slabPair k c (S d) (S (d-1)) (W d) (W (d-1)) =
      ((copies h q).card:ℂ) * ∑ x : Plane m l,
        cellPair k c (tile g f N M L x) (S d) (S (d-1)) (W d) (W (d-1)) := by
  dsimp only
  rw [← cell_full]
  simp only [cellPair,partition_density h q g f m l X Y c _ d,← mul_sum]
  rw [intervalIntegral.integral_const_mul,← intervalIntegral.integral_finsetSum
    (f := fun x t => Elliptic.cellDensity k c t (tile g f N M L x)
      (track h q k c X d) (track h q k c X (d-1)) (track h q k c Y d) (track h q k c Y (d-1)))
    (fun _ _ => (cellDensity_continuous ..).intervalIntegrable _ _)]
  ring

theorem ring_work (X Y : VectorField (Rect T N M) 2) (k : ℕ) (hc : 0 < c) :
    ringPair k c (track h q k c X) (track h q k c Y) =
      ((copies h q).card:ℂ) * ((1/2:ℂ) * Energy.work X (operator (rectFrame T N M) k c Y)) := by
  rw [(stationary (liftSquare h q Y) k hc).polarization hc]
  change (1/2:ℂ) * (∑ d, ⟪fields (liftSquare h q X) d,
    fields (operator (rectFrame T L L) k c (liftSquare h q Y)) d⟫_ℂ) = _
  rw [fields_work,operator_lift h q k hc,lift_work,mul_left_comm]

theorem total_pair (X Y : VectorField (Rect T N M) 2) (hc : 0 < c) :
    let S := track h q k c X
    let W := track h q k c Y
    (∑ d, ∑ x : Plane m l,
      cellLinear k c (tile g f N M L x) d S W) =
        (1/2:ℂ) * Energy.work X (operator (rectFrame T N M) k c Y) := by
  apply mul_left_cancel₀ (show ((copies h q).card:ℂ) ≠ 0 by exact_mod_cast (count_pos h q).ne')
  rw [← ring_work h q X Y k hc,mul_sum,ringPair]
  exact sum_congr rfl fun d _ => (partition_pair h q g f m l X Y c d).symm

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
