import KSVacuum.VarianceSymmetryBounds

/-!
# Combining exterior rates for the logarithmic coefficients and the classical term
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
section
variable {n m l : ℕ} {δ δ' μ ν C E : ℝ}

def ExteriorAt (F : (Edge n m l → GroupQ) → Vert n m l → ℝ)
    (δ μ C : ℝ) : Prop :=
  ∀ x S V W, Curvature V δ → Curvature W δ → Agree x S V W →
    |F V x - F W x| ≤ C * exp (-(μ*S))

theorem exterior_rate {F : (Edge n m l → GroupQ) → Vert n m l → ℝ}
    (h : ExteriorAt F δ μ C) (b : δ' ≤ δ) (q : ν ≤ μ) (d : C ≤ E)
    (p : 0 ≤ E) : ExteriorAt F δ' ν E := by
  intro x S V W hV hW u
  refine (h x S V W (hV.mono b) (hW.mono b) u).trans ?_
  exact mul_le_mul d (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right q (Nat.cast_nonneg _)))) (exp_pos _).le p

end

def groupedPrice (H K : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => H
  | _+1 => K

def exteriorPrice (C E : ℝ) := max |C| |E|

theorem exteriorPrice_nonneg (C E : ℝ) : 0 ≤ exteriorPrice C E :=
  (abs_nonneg _).trans (le_max_left ..)

section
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
variable (e : P.ParentBounds w α A γ J B D G R δ μ E K)
include e

theorem parentBounds_reduce {ν : ℝ} (p : 0 < ν) (h : ν ≤ μ) :
    P.ParentBounds w α A γ J B D G R δ ν E K := by
  refine ⟨e.radius,e.curvature,p,e.size,e.cost,?_⟩
  intro j hj
  exact exterior_rate (F := fun V => P.parentOrder w α A γ J B D G V j)
    (e.exterior j hj) le_rfl h le_rfl e.size
end

end KSVacuum.Haar.Forest.Rect.Mesh
