import KSVacuum.VarianceRootRepeatedChart

/-!
# A periodic logarithmic matrix for the entire Jacobian, before taking its diagonal
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal
namespace KSVacuum.Perturbed.Variance.Roots

open Hessian Hessian.Coordinates Hessian.Cover Matrix
open scoped MatrixOrder
variable {I J : Type} [Fintype I] [Fintype J] {x : I → ℝ} {k n : ℕ}
  {G : Hessian.Grid I} {H : Hessian.Grid J}
  {Q : (I → ℝ) → Mat I} {U : (J → ℝ) → Mat J}
  {f : (I → ℝ) → ℝ} {g : (J → ℝ) → ℝ} {ρ : J → I}
  {α β B C V c M L R t P : ℝ}
  (a : Well G α c M V R L k f) (b : Well H α c M V R L k g)
  (r : 0 < R) (s : R ≤ cubeSize V α c M L k) (p : 0 < β)
  (u : ∀ x ∈ closedBall 0 R, Spatial G β 11 B x f)
  (w : ∀ x ∈ closedBall 0 R, Spatial H β 11 B x g)
  (e : Coordinates.point R g = Coordinates.point R f ∘ ρ)
  (h : ∀ x ∈ ball 0 R, Intertwines ρ (Coordinates.matrix f x) (Coordinates.matrix g (x ∘ ρ)))
  (d : Apart ρ H P) (hx : x ∈ ball 0 (R/2))
variable [DecidableEq I] [DecidableEq J]

def logArray (A D : Mat I) :=
  (1/2:ℝ) • cfc log A + logCorrection (CFC.sqrt A) D

theorem logArray_repeat {A D : Mat I} {A' D' : Mat J}
    (l : Intertwines ρ A A') (m : Intertwines ρ D D') (y : A.PosDef) (z : A'.PosDef)
    (i : ∀ t ∈ Set.Icc (0:ℝ) 1, (blend (CFC.sqrt A) D t).det ≠ 0)
    (j : ∀ t ∈ Set.Icc (0:ℝ) 1, (blend (CFC.sqrt A') D' t).det ≠ 0) :
    Intertwines ρ (logArray A D) (logArray A' D') := by
  apply ((l.logarithm y z).smul (1/2:ℝ)).add
  apply Intertwines.integrate (curve_regular i) (curve_regular j)
  intro t ht
  have v := l.root y z
  have e : Intertwines ρ (blend (CFC.sqrt A) D t) (blend (CFC.sqrt A') D' t) :=
    (v.smul (1-t)).add (m.smul t)
  exact (e.inverse (i t ht) (j t ht)).mul (m.sub v)

attribute [local irreducible] pathRate directRate squareRate maxCharge jacInvRate
  matrixLogCost curveCost rootCost

theorem logArray_test (q : Family G α c M V k R L Q)
    (z : ∀ y ∈ ball 0 R, MatrixTest G β (n+1) B y Q)
    (p : 0 < β) (b : 0 ≤ B) (hy : x ∈ ball 0 R) (s : Small V α c M k L R) :
    MatrixTest G (diagonalRate V α c M β B R k n) n (diagonalCost V α c M β B R k n) x
      (fun y => logArray (Q y) (jacD (chart Q) y)) := by
  have l := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (q.center.rootCost_nonneg q.volume k)
  have d := max_charge q p b n
  have e := direct_rate q p (n+1)
  have y := correction_test q.geometry q.volume e d l
    (fun _ ht => principal_test q z p b ht)
    (fun _ ht => differential_test q z p b ht)
    (fun _ ht _ hu => blend_lower q s ht
      ((forward_test q z p b ht).smooth.differentiableAt (by simp)) hu) hy
  have w := matrix_log_test q p b hy z
  exact ((w.weaken (matrix_log_cost q p b (n+1)) (min_le_left ..)
    (Nat.le_succ n) le_rfl).scale (1/2:ℝ)).add
    (y.weaken (curve_cost q.volume e d l k n) (min_le_right ..) le_rfl le_rfl)

include a b r s u w e h hx in
theorem repeated_logArray :
    Intertwines ρ (logArray (averaged R f x) (jacD (chart (averaged R f)) x))
      (logArray (averaged R g (x ∘ ρ)) (jacD (chart (averaged R g)) (x ∘ ρ))) := by
  have y := repeated_inside ρ hx
  have l := (contractions r.le s).2
  have t := (a.forward_smooth (fun _ hy => (u _ hy).smooth) x hx).differentiableAt (by simp)
  have t' := (b.forward_smooth (fun _ hy => (w _ hy).smooth) (x ∘ ρ) y).differentiableAt (by simp)
  exact logArray_repeat (repeated_average a b e h hx) (repeated_jacD a b u w e h hx)
    (a.averaged_family.definite (ball_subset_closedBall hx))
    (b.averaged_family.definite (ball_subset_closedBall y))
    (fun _ ht => unit_of_lower (blend_lower a.averaged_family l hx t ht))
    (fun _ ht => unit_of_lower (blend_lower b.averaged_family l y t' ht))

end KSVacuum.Perturbed.Variance.Roots
