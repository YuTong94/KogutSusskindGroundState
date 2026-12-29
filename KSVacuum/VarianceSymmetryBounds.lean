import KSVacuum.VarianceSymmetryLocal
import KSVacuum.VarianceSymmetryControlled

/-!
# All finite angle chart derivatives and exponential weights from a common physical estimate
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
open Perturbed.Variance.Roots
variable {R μ E : ℝ} {K : ℕ → ℕ → ℝ}

/-- The two independent estimates on the physical rooted functions. Both are
formulated before selecting an angle box or taking the output derivatives. -/
structure ParentBounds (w : Window k) (α A γ J B : ℝ) (D : Responses g f c) (G : Entries)
    (R δ μ E : ℝ) (K : ℕ → ℕ → ℝ) : Prop where
  radius : 0 < R
  curvature : 0 < δ
  rate : 0 < μ
  size : 0 ≤ E
  cost : ∀ j ≤ 4, ∀ x : Vert n m l, ∀ X, ‖X‖ < R →
    Costed (K j) X (P.orderChart w α A γ J B D G j (root x))
  exterior : ∀ j ≤ 4, ∀ x S V W, Curvature V δ → Curvature W δ → Agree x S V W →
    |P.parentOrder w α A γ J B D G V j x - P.parentOrder w α A γ J B D G W j x| ≤
      E * exp (-(μ*S))

variable (e : P.ParentBounds w α A γ J B D G R δ μ E K)
include e

theorem orderChart_influence (hj : j ≤ 4) :
    Influence (project n m l v) (jetRadius R δ) μ E (K j)
      (P.orderChart w α A γ J B D G j v) := by
  let x := project n m l v
  apply costed_influence x (fun V => P.parentOrder w α A γ J B D G V j x)
    e.radius e.curvature e.rate e.size _ (e.exterior j hj x)
  intro X hX
  have a := e.cost j hj x X hX
  have u : P.orderChart w α A γ J B D G j (root x) =
      (fun Y => P.parentOrder w α A γ J B D G (shiftedParent 1 Y) j x) := by
    funext Y
    rw [orderChart,root_projects]
  rwa [u] at a

variable (fit : FitsWindow n m l L)
include fit

theorem parentJets_controlled (hj : j ≤ 4) (hr : 0 < r) {η : ℝ} (hη : 0 ≤ η)
    (a : η ≤ 2*influenceExponent μ r) :
    Controlled (P.parentJets w α A γ J B D G L j r) η
      (treePrice (jetRadius R δ) μ E (K j) η r) :=
  treeJet_controlled _ fit (fun v => P.orderChart_influence w j v e hj) hr hη a

theorem rescaledJets_controlled (hj : j ≤ 4) (hr : 0 < r) {η : ℝ} (hη : 0 ≤ η)
    (a : η ≤ 2*influenceExponent μ r) :
    Controlled (P.rescaledJets w α A γ J B D G L j r) η
      (|(k:ℝ)/(k:ℝ)^j| * treePrice (jetRadius R δ) μ E (K j) η r) :=
  controlled_scale (P.parentJets_controlled w L j r e fit hj hr hη a) _

end KSVacuum.Haar.Forest.Rect.Mesh
