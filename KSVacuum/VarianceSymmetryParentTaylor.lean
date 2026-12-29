import KSVacuum.VarianceSymmetryExpansion
import KSVacuum.VarianceSymmetryMild
import KSVacuum.VarianceSymmetryJets

/-!
# The degree 10 − 2j parent Taylor prescription on the aligned nontree box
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
variable (L j : ℕ) (v : Energy.Lattice) {C : ℝ}

def parentTaylor (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (L j : ℕ) (v : Energy.Lattice) (V : Edge n m l → GroupQ) :=
  ∑ d ∈ range (10-2*j+1), evaluate (P.parentJets w α A γ J B D G L j d) v V

theorem parentTaylor_eq :
    P.parentTaylor w α A γ J B D G L j v V =
      directionalSum (P.orderChart w α A γ J B D G j v) (10-2*j) (boxAngles n m l v L V) :=
  boxTaylor_eq v L V (P.orderChart w α A γ J B D G j) (10-2*j)

theorem parentTaylor_remainder
    (a : ContDiffAt ℝ (10-2*j : ℕ) (P.orderChart w α A γ J B D G j v) 0)
    (s : ContDiffOn ℝ (↑(10-2*j : ℕ)+1)
      (fun t : ℝ => P.orderChart w α A γ J B D G j v (t • boxAngles n m l v L V)) (Set.Icc 0 1))
    (b : ∀ t ∈ Set.Ioo (0:ℝ) 1, |iteratedDeriv (10-2*j+1)
      (fun u : ℝ => P.orderChart w α A γ J B D G j v (u • boxAngles n m l v L V)) t| ≤ C) :
    |P.orderChart w α A γ J B D G j v (boxAngles n m l v L V) -
      P.parentTaylor w α A γ J B D G L j v V| ≤ C / ((10-2*j+1).factorial : ℝ) :=
  boxTaylor_remainder v L V _ _ a s b

theorem parentTaylor_segment
    (a : ∀ t ∈ Set.Icc (0:ℝ) 1,
      ContDiffAt ℝ (↑(10-2*j : ℕ)+1) (P.orderChart w α A γ J B D G j v)
        (t • boxAngles n m l v L V))
    (b : ∀ t ∈ Set.Ioo (0:ℝ) 1, |iteratedFDeriv ℝ (10-2*j+1)
      (P.orderChart w α A γ J B D G j v) (t • boxAngles n m l v L V)
        (fun _ => boxAngles n m l v L V)| ≤ C) :
    |P.orderChart w α A γ J B D G j v (boxAngles n m l v L V) -
      P.parentTaylor w α A γ J B D G L j v V| ≤ C / ((10-2*j+1).factorial : ℝ) :=
  boxTaylor_segment v L V _ _ a b

variable (fit : FitsWindow n m l L) (inside : 2*L*δ ≤ cutRadius w α A γ J B)
include fit inside b₀

theorem aligned_order :
    P.orderChart w α A γ J B D G j v (boxAngles n m l v L V) =
      P.parentOrder w α A γ J B D G (windowLinks V (project n m l v) L) j (project n m l v) := by
  rw [orderChart,(boxAngles_chart v V b₀ fit w inside).2.1]

end KSVacuum.Haar.Forest.Rect.Mesh
