import KSVacuum.VarianceRootMotionChart

/-!
# Comparing the two radial Hessians based at different stationary points
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Matrix
open scoped MatrixOrder
variable {I : Type} {G : Hessian.Grid I} {i j k a : I}
  {α β γ η B C D M L V R : ℝ} {S d n : ℕ}
  {x y z : I → ℝ} {f g : (I → ℝ) → ℝ}
  {H K P Q : Mat I}
  (p : 0 < α) (q : 0 < β) (l : α ≤ β)
variable [Fintype I] (geo : G.Growth V d) (v : 0 ≤ V)


structure PotentialPair (G : Hessian.Grid I) (γ c M V : ℝ) (d : ℕ) (R L β B : ℝ)
    (a : I) (S : ℕ) (α A C : ℝ) (f g : (I → ℝ) → ℝ) : Prop where
  first : Well G γ c M V R L d f
  second : Well G γ c M V R L d g
  radius : 0 < R
  small : R ≤ cubeSize V γ c M L d
  rate : 0 < β
  control : ∀ y ∈ closedBall 0 R, Spatial G β 11 B y f
  control' : ∀ y ∈ closedBall 0 R, Spatial G β 11 B y g
  exponent : 0 < α
  narrow : α ≤ β/2/2
  movement : 0 ≤ A
  charge : 0 ≤ C
  change : ∀ i, |Coordinates.point R f i - Coordinates.point R g i| ≤ A * depthWeight G α a S i
  exterior : ∀ y ∈ closedBall 0 R, ∀ i j,
    |matrix f y i j - matrix g y i j| ≤ C * depthWeight G α a S i * attenuate G (β/2) i j

variable {c A : ℝ}
  (z₀ : PotentialPair G γ c M V d R L β B a S α A C f g)
  (hx : x ∈ closedBall 0 (R/2))

def shiftedChange (V β B A C : ℝ) (d : ℕ) := C + B * price V (β/2) d * A

def averageChange (V β B A C : ℝ) (d : ℕ) :=
  2 * (shiftedChange V β B A C d * price V (2*(β/2)) d)

namespace PotentialPair
include z₀

theorem price_nonneg : 0 ≤ B := (z₀.control 0 (mem_closedBall_self z₀.radius.le)).pos

theorem shifted_nonneg : 0 ≤ shiftedChange V β B A C d :=
  add_nonneg z₀.charge (mul_nonneg (mul_nonneg z₀.price_nonneg
    (Hessian.price_nonneg z₀.first.family.volume (half_pos z₀.rate) d)) z₀.movement)

include hx in
theorem shifted_entries (i j : I) :
    |matrix f (Coordinates.point R f + x) i j - matrix g (Coordinates.point R g + x) i j| ≤
      shiftedChange V β B A C d * depthWeight G α a S i * attenuate G (β/2) i j := by
  have m := z₀.first.family
  have v := in_cube z₀.first.half hx
  have w := in_cube z₀.second.half hx
  have t := depth_variation z₀.exponent (half_pos z₀.rate) m.geometry m.volume
    (convex_closedBall 0 R) (f := fun y => matrix f y i j)
    (fun y hy => (z₀.control y hy).hessian i j) (by norm_num) z₀.narrow z₀.movement v w
    (a := a) (S := S) (fun k => by rw [Pi.add_apply,Pi.add_apply,add_sub_add_right_eq_sub]; exact z₀.change k)
  apply (abs_sub_le _ (matrix f (Coordinates.point R g + x) i j) _).trans
  exact (add_le_add t (z₀.exterior _ w i j)).trans_eq (by unfold shiftedChange; ring)

include hx in
theorem average :
    RowMotion G α a S (averageChange V β B A C d) (averaged R f x) (averaged R g x) := by
  have u := z₀.first.family.recenter z₀.first.half
  have w := z₀.second.family.recenter z₀.second.half
  apply RowMotion.integrate (u.regular hx) (w.regular hx)
  intro t ht
  have b := weight_range ht
  have m := RowMotion.of_entries (half_pos z₀.rate) u.geometry u.volume z₀.shifted_nonneg
    (H := matrix f (Coordinates.point R f + t • x)) (K := matrix g (Coordinates.point R g + t • x))
    (z₀.shifted_entries (u.along hx ht))
  exact m.scale (t := Hessian.weight t) (by rw [abs_of_nonneg b.1]; exact b.2)

theorem charts : ChartPair G γ c (2*M) V d (R/2) (2*L) (β/2) (2*B) a S α
    (averageChange V β B A C d) (averaged R f) (averaged R g) :=
  ⟨z₀.first.averaged_family,z₀.second.averaged_family,half_pos z₀.radius,
    (contractions z₀.radius.le z₀.small).2,half_pos z₀.rate,mul_nonneg zero_le_two z₀.price_nonneg,
    fun _ hy => averaged_local z₀.first.half hy z₀.control,
    fun _ hy => averaged_local z₀.second.half hy z₀.control',
    z₀.exponent,fun _ hy =>
      z₀.average (closedBall_subset_closedBall (half_le_self (half_pos z₀.radius).le) hy)⟩

end PotentialPair

end KSVacuum.Perturbed.Variance.Roots
