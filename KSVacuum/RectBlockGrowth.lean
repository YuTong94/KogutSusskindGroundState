import KSVacuum.RectBlockRealization
import KSVacuum.EllipticPeriodicFormStencilBound
import KSVacuum.RectLiftEstimate

/-!
# Growth of the tree potential in the weighted row norm
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Linearized

open Atlas TreeChart Multiplicative Mesh Finset
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open PeriodicGrid.Forms Fin.CommRing
open Exhaustion.Energy
variable {k n m l N M T : ℕ}
  (g : Partition k N n) (f : Partition k M m)
  (x y τ : ℤ) (a : Fin 3) (U : Exhaustion.PlaneR)
  (P : Mesh k N M T n m l) (A : Edge N M T → ℍ)
  (i : Fin 3) (v : Vert N M T) (e : Edge n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero k]
  (Q : Mesh k N M (l*k) n m l) (Z : Edge N M (l*k) → ℍ)
  (h : Ordinary Q.east) (d : Ordinary Q.north) (s : ∀ τ, Q.time.axis.t τ = τ*k)
open PeriodicGrid
variable (b : Plane n m) (t : Fin l) (δ β : ℝ) (R : Edge n m l → Color)
  (aβ : 0 < β) (pδ : 0 ≤ δ)
  (m₀ : Mild (b.1,b.2,ZMod.finEquiv l t) δ R)

theorem time_radius (a : Fin l) :
    (Hessian.Grid.cycle l).dist (ZMod.finEquiv l t) (ZMod.finEquiv l a) =
      timeDistance (-t+a) := by
  have w (v : Fin l) : clock v = - ZMod.finEquiv l v := by
    rw [clock,← map_natCast (ZMod.finEquiv l),Fin.cast_val_eq_self]
  change (ZMod.finEquiv l t - ZMod.finEquiv l a).valMinAbs.natAbs = _
  rw [← clock_dist,w,map_add,map_neg,neg_add,neg_neg,sub_eq_add_neg]

theorem near_trip (z : Forms.Label l n m) :
    let d := (PeriodicGrid.grid n m).dist z.2.2 b + timeDistance (-t+z.1)
    Near d (b.1,b.2,ZMod.finEquiv l t)
      (z.2.2.1,z.2.2.2,ZMod.finEquiv l z.1) := by
  rw [show (PeriodicGrid.grid n m).dist z.2.2 b = _ from
    (PeriodicGrid.grid n m).sym z.2.2 b]
  dsimp only
  rw [← torus_iff]
  change max ((Hessian.Grid.cycle n).dist b.1 z.2.2.1)
    (max ((Hessian.Grid.cycle m).dist b.2 z.2.2.2)
      ((Hessian.Grid.cycle l).dist _ _)) ≤
    max ((Hessian.Grid.cycle n).dist b.1 z.2.2.1)
      ((Hessian.Grid.cycle m).dist b.2 z.2.2.2) + _
  rw [time_radius]
  omega

def growthPrice (β : ℝ) := 2*Rect.logCost / (β/2/2/2)

include aβ in
theorem growthPrice_pos : 0 < growthPrice β :=
  div_pos (mul_pos two_pos logCost_pos) (by positivity)

include aβ pδ m₀ in
theorem row_growth : RowData (data (imaginary R) a) (-t) b β (growthPrice β * δ) := by
  intro z
  let e : Edge n m l := ((z.2.2.1,z.2.2.2,ZMod.finEquiv l z.1),z.2.1)
  have h := m₀ e _ (near_trip b t z)
  have y := (norm_le_pi_norm (R e) a).trans h
  change ‖(colour (embed (R e)) a:ℂ)‖ ≤ _
  rw [colour_embed,Complex.norm_real]
  refine y.trans ?_
  rw [Nat.cast_add]
  let d := trip (-t+z.1) z.2 b
  have w : 0 < β/2/2/2 := by positivity
  have l := (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num)).trans
    (Real.add_one_le_exp (β/2/2/2 * d))
  have h₀ := mul_le_mul_of_nonneg_left l (mul_nonneg (growthPrice_pos β aβ).le pδ)
  refine le_trans ?_ h₀
  change Rect.logCost * (2*d*δ) ≤ _
  rw [growthPrice]
  exact le_of_eq (by field_simp)

end KSVacuum.Haar.Forest.Rect.Linearized
