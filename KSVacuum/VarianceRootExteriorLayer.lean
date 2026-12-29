import KSVacuum.VarianceRootExteriorCollect

/-!
# The exterior comparison at an ordered variance join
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
variable (r : 0 < R) (b : 0 ≤ B) (c : 0 ≤ C)
  (u : ∀ x, Test x 4 (attenuate G β i) B f)
  (w : ∀ x, Test x 4 (attenuate G β i) B g)
  (m : ∀ y ∈ closedBall 0 R, |f y - g y| ≤ C * depthWeight G α a S i)
variable {J : Type} [Fintype J] {ρ : J → I} (o : Occupancy ρ D) (hD : 0 ≤ D)
  {Y Z : J → (I → ℝ) → ℝ}
variable {p₀ : (I → ℝ) → I → ℝ} {U U' : Fields I} {W W' : J → Fields I} {s t k₀ r₀ r₁ : ℕ}


structure ComparedRoots (G : Hessian.Grid I) (V β B D : ℝ) (d : ℕ)
    (p₀ : (I → ℝ) → I → ℝ) (ρ : J → I) (U : Fields I) (W : J → Fields I)
    (U' : Fields I) (W' : J → Fields I) : Prop where
  geometry : G.Growth V d
  volume : 0 ≤ V
  exponent : 0 < β
  price : 0 ≤ B
  occupancy : Occupancy ρ D
  size : 0 ≤ D
  first : Split p₀ U W
  second : Split p₀ U' W'
  control : ∀ s ≤ 2, ∀ r, s+r ≤ 3 → ∀ j x,
    Test x 4 (attenuate G β (ρ j)) B (portion U (W j) s r)
  control' : ∀ s ≤ 2, ∀ r, s+r ≤ 3 → ∀ j x,
    Test x 4 (attenuate G β (ρ j)) B (portion U' (W' j) s r)

def LayerChange (G : Hessian.Grid I) (α : ℝ) (a : I) (S : ℕ) (R C : ℝ) (t : ℕ)
    (ρ : J → I) (U : Fields I) (W : J → Fields I) (U' : Fields I) (W' : J → Fields I) :=
  ∀ s ≤ t, ∀ r, s+r ≤ 3 → ∀ j, ∀ x ∈ closedBall 0 R,
    |portion U (W j) s r x - portion U' (W' j) s r x| ≤ C * depthWeight G α a S (ρ j)

def joinedChange (V β B C D R : ℝ) (d : ℕ) :=
  pairChange V β B C R (gradientFold V β B D d) (gradientSpread V β B C D R d) d

variable (z₀ : ComparedRoots G V β B D d p₀ ρ U W U' W')
  (z₁ : LayerChange G α a S R C t ρ U W U' W')
  (tt : t ≤ 2)

namespace ComparedRoots
include z₀ r c

theorem joined_nonneg : 0 ≤ joinedChange V β B C D R d := by
  have f := fold_nonneg z₀.exponent z₀.volume z₀.price z₀.size d
  have s := spread_nonneg z₀.exponent z₀.volume r z₀.price c z₀.size d
  have t := gradient_change_nonneg z₀.exponent z₀.volume r z₀.price c d
  exact mul_nonneg (add_nonneg (mul_nonneg t f) (mul_nonneg z₀.price s))
    (price_nonneg z₀.volume (half_pos z₀.exponent) d)

include p l z₁ tt in
theorem pair (j : J) (hx : x ∈ closedBall 0 (R/2)) (k : s ≤ t) (k' : k₀ ≤ t)
    (h : s + r₀ ≤ 3) (h' : k₀ + r₁ ≤ 3) :
    |join (portion U (W j) s r₀) (coeff U k₀ r₁) x -
      join (portion U' (W' j) s r₀) (coeff U' k₀ r₁) x| ≤
      joinedChange V β B C D R d * depthWeight G (α/2/2/2) a S (ρ j) := by
  apply join_comparison p z₀.exponent l z₀.geometry z₀.volume r z₀.price c
    (z₀.control s (k.trans tt) r₀ h j) (z₀.control' s (k.trans tt) r₀ h j) (z₁ s k r₀ h j)
    (fold_nonneg z₀.exponent z₀.volume z₀.price z₀.size d)
    (spread_nonneg z₀.exponent z₀.volume r z₀.price c z₀.size d) hx
  · intro i
    rw [z₀.first.components,grad_sum (F := fun a => portion U (W a) k₀ r₁)
      (fun a _ => z₀.first.regular a k₀ r₁)]
    exact gradient_total z₀.exponent z₀.geometry z₀.volume z₀.price z₀.occupancy z₀.size i
      (fun a => z₀.control _ (k'.trans tt) _ h' a x)
  intro i
  rw [z₀.first.components,z₀.second.components,
    grad_sum (F := fun a => portion U (W a) k₀ r₁) (fun a _ => z₀.first.regular a k₀ r₁),
    grad_sum (F := fun a => portion U' (W' a) k₀ r₁) (fun a _ => z₀.second.regular a k₀ r₁)]
  exact gradient_total_difference p z₀.exponent l z₀.geometry z₀.volume r z₀.price c
    z₀.occupancy z₀.size hx i (z₀.control k₀ (k'.trans tt) r₁ h')
    (z₀.control' k₀ (k'.trans tt) r₁ h') (z₁ k₀ k' r₁ h')

end ComparedRoots

end KSVacuum.Perturbed.Variance.Roots
