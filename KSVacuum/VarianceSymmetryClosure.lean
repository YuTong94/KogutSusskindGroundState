import KSVacuum.VarianceSymmetryAdmissible
import KSVacuum.VarianceSymmetryReady
import KSVacuum.VarianceSymmetryLogBox

/-!
# Finite extraction with uniform exponential weights and fourth-order errors
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

def parentCharge (k : ℕ) (C E Q : ℝ) (K : ℕ → ℕ → ℝ) :=
  C + (5 * (E + finitePrice 4 (fun j => K j (11-2*j))) + Q/k)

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
variable {μ ρ R E C Q : ℝ} {K : ℕ → ℕ → ℝ}
  (hρ : 0 < ρ) (hQ : 0 ≤ Q)
  (e : P.ParentBounds w α A γ J B D G R (curvatureLimit w α A γ J B / 2) μ E K)
  (a : TaylorReady w α A γ J B μ ρ R z)
  (fit : FitsWindow n m l (treeDepth μ z))
  (b : Curvature V (threshold ρ (k*z)))
  (gap : ∀ x : Vert n m l,
    |P.quadraticGap w α A γ J B D G (treeDepth μ z) D' (root x) V| ≤ Q * exp (-μ * logBox μ z))
  (u : P.RootedPerSite w α A γ J B ρ z D G V C)
attribute [local irreducible] totalCost supplementCost forceLimit tolerance
include s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size
include hρ hQ e a fit b gap u
attribute [local irreducible] curvatureLimit

/-- The finite torus output has the required weighted summability at a
common rate, simultaneous colour invariance and both per-site logarithmic
bounds. The separate quadratic discrepancy allows for the cover tail. -/
theorem finite_parent_closed :
    Series.Admissible (P.rescaledJets w α A γ J B D G (treeDepth μ z))
        (tensorRate μ) (tensorPrice k R (curvatureLimit w α A γ J B / 2) μ E K) ∧
    P.FiniteParent w α A γ J B ρ z D G V (treeDepth μ z) D' (parentCharge k C E Q K) := by
  have s := a.parent.trans (half_le_self (curvatureLimit_pos bB w α A γ J).le)
  have r : logBox μ z < treeDepth μ z := by unfold treeDepth; omega
  refine ⟨P.rescaledJets_admissible w (treeDepth μ z) e fit,?_⟩
  refine P.finite_parent_logBox V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b size s
    (treeDepth μ z) 1 D' z a.positive a.small e.rate hρ
    (mul_nonneg (by norm_num) logCost_pos.le) e.size
    (finitePrice_nonneg 4 (fun j => K j (11-2*j))) hQ a.scale fit a.chart r
    (fun x => treeDepth_angle V (root x) b fit) a.room e.cost
    (fun _ hj => finitePrice_bound hj (fun j => K j (11-2*j))) ?_ gap u
  intro i hi x W hW hA
  rw [neg_mul]
  exact e.exterior i hi x _ _ W ((curvature_frame _).mpr (b.mono a.parent)) hW hA

end KSVacuum.Haar.Forest.Rect.Mesh
