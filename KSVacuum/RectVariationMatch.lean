import KSVacuum.RectVariationComparison

/-!
# Verifying the two local comparisons at small curvature on sufficiently long periods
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

attribute [local irreducible] classicalCost trialWidth tolerance reachAt

def forestWindows (V : Edge n m l → GroupQ) (i : P.Scalar) := align V (P.location i)

theorem in_depth {a : P.Scalar} (h : P.scalarGrid.d i a < trialWidth w α A γ J B) :
    P.siteDist (P.location i) a + reachAt w α A γ J (tolerance w α A γ J B) 2 ≤
      depthAt w α A γ J B := by
  unfold depthAt
  refine Nat.add_le_add ?_ (le_max_right _ _)
  exact (Nat.cast_le (α := ℝ)).mp (h.le.trans (Nat.le_ceil _))

theorem at_center {a : P.Scalar} (h : P.location a = P.location i) :
    P.siteDist (P.location i) a + reachAt w α A γ J (tolerance w α A γ J B) 1 ≤
      depthAt w α A γ J B := by
  rw [siteDist,h,Grid.self]
  unfold depthAt
  exact Nat.add_le_add (Nat.zero_le _) (le_max_left _ _)

include s₀ p lγ cells bB hσ b₀ size small

theorem verify_frames :
    P.GoodFrame w D G σ α A γ J B V (P.forestWindows V) := by
  have hu : ‖(0 : P.Scalar → ℝ)‖ ≤ w.core := by rw [norm_zero]; exact w.core_pos.le
  have ep := tolerance_pos bB w α A γ J
  unfold curvatureLimit at small
  obtain ⟨_,y⟩ := le_min_iff.mp small
  obtain ⟨y₁,y₂⟩ := le_min_iff.mp y
  constructor
  · intro i j m hj _
    have a := P.classical_close (P.location i) V w s₀ p cells lγ 0 hσ b₀
      ![m,j] 1 ep size y₂ (P.in_depth w i hj) hu
    rw [Coordinates.pair,Coordinates.pair] at a
    exact a
  intro i j t
  have a := P.classical_close (P.location i) V w s₀ p cells lγ 0 hσ b₀
    ![j] 0 ep size y₁ (P.at_center w i t) hu
  rw [Coordinates.one,Coordinates.one,P.flat_force s₀ p lγ w cells σ,Pi.zero_apply,sub_zero] at a
  exact a

end KSVacuum.Haar.Forest.Rect.Mesh
