import KSVacuum.RectLiftMinimum

/-!
# Quadratic remainder for each product of two lifted links
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open StarBlock Atlas.ArrayChart
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (s : P.Star) (a : P.Slot) (e : P.Residual) (j : Fin 6)
  (w : Window k) (y : P.Residual → Color)
open TreeChart TreeChart.Series Hessian.Coordinates Metric
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {d : ℕ} {g f : Uneven.AxisMap d} {c α γ J K σ A : ℝ}
  {D : Responses g f c} {G : Entries} (s₀ : Series.Admissible G α A) (p : 0 < α)
  (a₀ : Assignment D γ J K) (lγ : 0 < γ) (t : ClassicalSymmetry G) (b : Curvature V w.parent)
  (u : P.Scalar → ℝ)
variable (hσ : |σ| ≤ 1) {L R ε : ℝ}
  (T₀ : P.Scalar → Vert n m l → GroupQ) (e₀ : 0 ≤ ε)
variable {B β z E : ℝ} {X Y : ℕ} (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
variable {δ : ℝ} (b₀ : Curvature V δ) (i : P.Scalar)
variable (size : FitsWindow n m l (depthAt w α A γ J B))
  (small : δ ≤ curvatureLimit w α A γ J B)

attribute [local irreducible] totalCost supplementCost forceLimit tolerance
variable {X₀ : Edge n m l → Color}
variable (strict : δ < curvatureLimit w α A γ J B)
variable (sδ : δ ≤ curvatureLimit w α A γ J B/2)
  (hX : ‖X₀‖ ≤ chartRadius w α A γ J B)
open Linearized
open Jets
variable (f₀ : Edge N M T) (X₁ : Edge n m l → Color)
variable (a b' : Fin 3) (d₀ : Edge N M T)

def liftError (w : Window k) (α A γ J B : ℝ) :=
  (stationaryRate w α A γ J B 2 + stationaryRate w α A γ J B 2)^2

theorem liftError_nonneg (w : Window k) (α A γ J B : ℝ) :
    0 ≤ liftError w α A γ J B := sq_nonneg _

include s₀ p lγ cells bB size t q₁ q₂ grid hc hσ

include hX in
theorem pair_remainder :
    ‖P.liftLink w α A γ J B D G σ 1 f₀ X₀ * P.liftLink w α A γ J B D G σ 1 d₀ X₀ - 1 -
      (P.linearLift w α A γ J B D G σ X₀ f₀ + P.linearLift w α A γ J B D G σ X₀ d₀)‖ ≤
      liftError w α A γ J B * ‖X₀‖ * ‖X₀‖ := by
  let F := P.liftLink w α A γ J B D G σ 1
  let H (x) := F f₀ x * F d₀ x
  have rates (e) (x : Edge n m l → Color) (h : x ∈ closedBall (0 : Edge n m l → Color) ‖X₀‖) :
      At 2 x (F e) 1 (stationaryRate w α A γ J B 2) := by
    rw [mem_closedBall,dist_zero_right] at h
    exact P.stationary_fields 1 w s₀ p lγ t hσ q₁ q₂ grid hc cells bB
      (trivial n m l) size (half_pos (curvatureLimit_pos bB w α A γ J)).le (h.trans hX) e 2
  have r (x) (h : x ∈ closedBall (0 : Edge n m l → Color) ‖X₀‖) :=
    (rates f₀ x h).mul (rates d₀ x h)
  have t₀ := quadratic_remainder (f := H) (x := X₀) (R := ‖X₀‖)
    (liftError_nonneg w α A γ J B) (fun x h => (r x h).smooth)
    (fun x h => by simpa only [H,liftError,one_mul] using (r x h).bound 2 le_rfl) le_rfl
  have m₀ := mem_closedBall_self (x := (0 : Edge n m l → Color)) (norm_nonneg X₀)
  have s (e) : F e 0 = 1 := by
    simp only [F,liftLink,shifted_zero,P.saddle_one w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size,Pi.one_apply,map_one]
  have d := ((r 0 m₀).smooth.differentiableAt (by norm_num)).hasFDerivAt
  have u : HasDerivAt (fun t : ℝ => t • X₀) X₀ 0 := by
    simpa only [one_smul,id_eq] using (hasDerivAt_id (0:ℝ)).smul_const X₀
  have p₀ := d.comp_hasDerivAt_of_eq 0 u (zero_smul ℝ X₀).symm
  have g₀ := (P.stationary_tangent w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size (exponential_tangent X₀)).pair f₀ d₀
  rw [colourField_imaginary] at g₀
  have c : fderiv ℝ H 0 X₀ = P.linearLift w α A γ J B D G σ X₀ f₀ + P.linearLift w α A γ J B D G σ X₀ d₀ := by
    apply p₀.unique
    have i (t : ℝ) : shiftedParent (1 : Edge n m l → GroupQ) (t • X₀) = exponential X₀ t := by
      funext e; simp [shiftedParent,exponential]
    simp only [Function.comp_def,F,liftLink,i]
    simpa only [map_mul] using g₀
  rw [c,show H 0 = 1 by simp only [H,s,one_mul]] at t₀
  exact t₀

end KSVacuum.Haar.Forest.Rect.Mesh
