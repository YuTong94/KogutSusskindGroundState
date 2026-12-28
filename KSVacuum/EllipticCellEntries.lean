import KSVacuum.EllipticCellDecay

/-!
# The assigned matrix, its total and its pairwise exponential estimate
-/

noncomputable section
open Finset Real
namespace KSVacuum.Uneven.Slab.Elliptic

open scoped InnerProductSpace ComplexConjugate
open LinearMap
variable {k m N : ℕ} [NeZero m] [NeZero N] {g f : AxisMap k}
variable {D : ℂ} {B c t α H : ℝ} (h : g.Regular m N) (p' : f.Regular m N)
  (a : Parameters D c t B)
variable {T : ℕ} {i j : Link m}
variable {β : ℝ} {z : Site N}
variable (hc : 0 < c) (e : scale c ≤ B)
variable [NeZero T] (i : Link m)
open scoped ComplexOrder

abbrev Source (T m : ℕ) := Fin T × Link m

def atPlane (h : g.Regular m N) (p' : f.Regular m N) (hc : 0 < c) (e : scale c ≤ B)
    (j : Fin T) (s : Source T m) :=
  sampled h p' hc e s.2 0 (s.1-j)

def assigned (h : g.Regular m N) (p' : f.Regular m N) (hc : 0 < c) (e : scale c ≤ B)
    (T : ℕ) [NeZero T] (x : Site m) :=
  cellMatrix k c (cellSites g f N x) (atPlane h p' hc e (0:Fin T)) (atPlane h p' hc e 1)

theorem assigned_posSemidef (x : Site m) :
    (assigned h p' hc e T x).PosSemidef :=
  cellMatrix_positive _ _ k hc _

theorem assigned_at (x : Site m) (s t : Source T m) :
    assigned h p' hc e T x s t =
      cellPair k c (cellSites g f N x)
        (sampled h p' hc e s.2 0 s.1) (sampled h p' hc e s.2 0 (s.1-1))
        (sampled h p' hc e t.2 0 t.1) (sampled h p' hc e t.2 0 (t.1-1)) := by
  simp only [assigned,cellMatrix,atPlane,Matrix.of_apply,sub_zero]

theorem assigned_total (i j : Link m) (s : Fin T) :
    ∑ d, ∑ x, assigned h p' hc e T x (d-s,j) (d,i) =
      (1/2:ℂ) * effectiveEntry h p' hc e i j 0 s := by
  rw [← normalized_entry]
  simp only [ringPair,assigned_at,cell_partition,sub_right_comm]

def trip (x : Site m) (s : Source T m) := travel s.2 x s.1

def cellConstant (B : ℝ) := B/2 * localCost B^2

theorem cellConstant_nonneg (p : 0 < B) : 0 ≤ cellConstant B := by
  unfold cellConstant
  positivity

theorem assigned_bound (w : Rate B α) (u : α ≤ jointExponent B)
    (v : ColumnMass g m N) (b : ColumnMass f m N) (x : Site m) (s t : Source T m) :
    ‖assigned h p' hc e T x s t‖ ≤
      cellConstant B * exp (-(α * trip x s)) * exp (-(α * trip x t)) := by
  rw [assigned_at]
  apply (cellPair_bound hc e (cell_curvature h p' hc e s.2 w u v b s.1 x)
    (cell_curvature h p' hc e t.2 w u v b t.1 x)).trans_eq
  unfold cellConstant trip
  ring

end KSVacuum.Uneven.Slab.Elliptic
