import KSVacuum.VarianceSymmetryCost
import KSVacuum.VarianceSymmetryWeak
import KSVacuum.VarianceSymmetryRate
import KSVacuum.VarianceSymmetryCompare

/-!
# The finite parent step from a derivative budget, a distant-link bound and quadratic matching
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas StarBlock Atlas.ArrayChart
open TreeChart TreeChart.Series Hessian.Coordinates
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
open Perturbed.Variance
variable {k n m l N M T : ℕ}
variable (P : Mesh k N M T n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (w : Window k)
variable {d : ℕ} {g f : Uneven.AxisMap d} {c α γ J A : ℝ}
  {D : Responses g f c} {G : Entries} (s₀ : Series.Admissible G α A) (p : 0 < α)
  (lγ : 0 < γ) (t : ClassicalSymmetry G) (s₁ : LowerSymmetry G)
variable {B β : ℝ} {X Y : ℕ} (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
variable {δ : ℝ} (b₀ : Curvature V δ)
  (size : FitsWindow n m l (depthAt w α A γ J B))
  (small : δ ≤ curvatureLimit w α A γ J B)
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable (L j r : ℕ) (v : Energy.Lattice)
variable {d' : ℕ} {g' f' : Uneven.AxisMap d'} {c' : ℝ}
  (D' : Responses g' f' c') (z : ℝ)
open Perturbed.Variance.Roots
variable {ρ C μ U E A₁ Q R : ℝ} {K : ℕ → ℕ → ℝ}
  (hz : 0 < z) (h1 : z ≤ 1) (hμ : 0 < μ) (hρ : 0 < ρ)
  (hU : 0 ≤ U) (hE : 0 ≤ E) (hC : 0 ≤ C) (hQ : 0 ≤ Q)
  (scale : windowAngle k μ ρ U r z ≤ z^((46:ℝ)/100))
  (fit : FitsWindow n m l L) (inside : 2*L*δ ≤ cutRadius w α A γ J B)
  (depth : logBox μ z < L)
  (angles : ∀ x : Vert n m l, ‖boxAngles n m l (root x) L V‖ ≤ windowAngle k μ ρ U r z)
  (room : windowAngle k μ ρ U r z < R)
  (cost : ∀ j ≤ 4, ∀ x : Vert n m l, ∀ X, ‖X‖ < R →
    Costed (K j) X (P.orderChart w α A γ J B D G j (root x)))
  (price : ∀ j ≤ 4, K j (11-2*j) ≤ C)
  (outside : ∀ j ≤ 4, ∀ x, ∀ W, Curvature W (curvatureLimit w α A γ J B/2) →
    Agree x (logBox μ z) (changeFrame V (align V x)) W →
    |P.parentOrder w α A γ J B D G (changeFrame V (align V x)) j x -
      P.parentOrder w α A γ J B D G W j x| ≤ E * exp (-μ * logBox μ z))
  (gap : ∀ x : Vert n m l, |P.quadraticGap w α A γ J B D G L D' (root x) V| ≤
    Q * exp (-μ * logBox μ z))
  (u : P.RootedPerSite w α A γ J B ρ z D G V A₁)
attribute [local irreducible] totalCost supplementCost forceLimit tolerance
include s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size
include b₀ small fit inside depth angles room cost price outside

theorem parentTaylor_allowance (hj : j ≤ 4) (x : Vert n m l) :
    |P.parentOrder w α A γ J B D G V j x -
      P.parentTaylor w α A γ J B D G L j (root x) V| ≤
      taylorAllowance k μ ρ U r E C z j := by
  have a := P.parentTaylor_cost V w L j (root x) hj (cost j hj x)
    ((angles x).trans_lt room) (price j hj) (angles x)
  exact P.parentTaylor_compare V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b₀ size small L j x
    fit inside depth (outside j hj x) hj a

include hz h1 hμ hρ hU hE hC hQ scale gap u

theorem finite_parent_logBox :
    P.FiniteParent w α A γ J B ρ z D G V L D' (A₁ + (5*(E+C) + Q/k)) := by
  have hk : 0 < k := by have := P.east.large; omega
  have a (j : ℕ) (hj : j ≤ 4) (x : Vert n m l) :=
    P.parentTaylor_allowance V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b₀ size small L j r z fit inside depth
      angles room cost price outside hj x
  exact P.finite_parent_rate V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size L D' z hz.le a gap u (by positivity)
    (logBox_loss_four hk hz h1 hμ hρ hU hE hC hQ scale)

end KSVacuum.Haar.Forest.Rect.Mesh
