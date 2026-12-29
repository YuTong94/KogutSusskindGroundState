import KSVacuum.EllipticPeriodicFormDecay

/-!
# Weighted absolute summability of the rectangular cell matrices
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

variable (fam : Family g f m l N M c B α) (hc : 0 < c) (e : scale c ≤ B) (u : Rate B α)
variable (D : Columns g f T m l N M c) (h : N ∣ L) (q : M ∣ L)
    (x : Plane m l) (d : Fin T) (U F : Data T m l)

def densityCost (B α : ℝ) := B/2 * (sitePrice B α)^2
def normCost (B α : ℝ) := densityCost B α * shellPrice (α/2/2)^2

theorem densityCost_nonneg (p : 0 < B) (α : ℝ) : 0 ≤ densityCost B α := by
  unfold densityCost
  positivity

theorem normCost_nonneg (p : 0 < B) (α : ℝ) : 0 ≤ normCost B α :=
  mul_nonneg (densityCost_nonneg p _) (sq_nonneg _)

omit [NeZero T] in
theorem distance_nonneg (i : Label T m l) : 0 ≤ distanceTo x d i := by
  unfold distanceTo PeriodicGrid.trip Hessian.Grid.d
  positivity

theorem shell_sum {β : ℝ} (p : 0 < β) :
    ∑ i : Label T m l, exp (-(β/2)*distanceTo x d i) ≤ shellPrice β := by
  rw [Fintype.sum_prod_type]
  have e := trip_shell (T := T) p x
  rw [← Equiv.sum_comp (Equiv.addLeft d)] at e
  exact e

include fam hc e u in
theorem Columns.entry_bound (i j : Label T m l) :
    ‖D.matrix h q x d i j‖ ≤ densityCost B α *
      exp (-(α/2/2 * distanceTo x d i)) * exp (-(α/2/2 * distanceTo x d j)) := by
  apply (cellPair_bound hc e (D.curvature fam hc e u h q x d i)
    (D.curvature fam hc e u h q x d j)).trans_eq
  unfold densityCost
  ring

def cellNorm (x : Plane m l) (d : Fin T) (γ : ℝ) (A : Matrix (Label T m l) (Label T m l) ℂ) :=
  ∑ i, ∑ j, exp (γ * max (distanceTo x d i) (distanceTo x d j)) * ‖A i j‖

include fam hc e u in
theorem Columns.cell_bound :
    cellNorm x d (α/2/2/2) (D.matrix h q x d) ≤ normCost B α := by
  let β := α/2/2
  have w := (quarter_rate u).pos
  have p := densityCost_nonneg u.positive α
  let C (i : Label T m l) := exp (-(β/2)*distanceTo x d i)
  have hp : 0 ≤ ∑ i, C i := sum_nonneg fun _ _ => (exp_pos _).le
  have hu : ∑ i, C i ≤ shellPrice β := shell_sum x d w
  unfold normCost
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hu 2) p)
  rw [sq,sum_mul]
  simp only [cellNorm,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  apply (mul_le_mul_of_nonneg_left (D.entry_bound fam hc e u h q x d i j) (exp_pos _).le).trans
  rw [mul_assoc (densityCost B α),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (two_decay w.le (distance_nonneg x d i) (distance_nonneg x d j)) p

end Forms

end PeriodicGrid

end KSVacuum.Uneven.Slab.Elliptic
