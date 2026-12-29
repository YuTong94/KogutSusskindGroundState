import KSVacuum.RectVariationMatch

/-!
# The uniform Hessian gap throughout the classical and corrected cubes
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

attribute [local irreducible] totalCost supplementCost forceLimit errorBound tolerance

include s₀ p lγ cells bB b₀ size small t q₁ q₂ grid hc

include hσ in
theorem classical_family :
    Family P.scalarGrid (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J)
      (multiplicity k*8) 3 (freeRadius w α A γ J B) (variationBound w α A γ J)
      (matrix (P.classical w D G σ V)) := by
  have e := (tolerance_pos bB w α A γ J).le
  have q := P.verify_frames V w s₀ p lγ hσ cells bB b₀ size small
  have u := b₀.mono (small.trans (curvatureLimit_le _ _ _ _ _ _))
  have f := P.classicalFrames V w s₀ p lγ t u (P.forestWindows V) e q₁ q₂ grid hc cells bB q.1
  have z : 0 + loss k (trialWidth w α A γ J B) (tolerance w α A γ J B) ≤
      3*Linearized.gapConstant k B/8 := by
    linarith only [(tolerance_bound bB w α A γ J).1,Linearized.gapConstant_pos k bB]
  have a := (P.classicalComparison s₀ p lγ cells bB hσ u z f).family
  rw [mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))] at a
  exact a

theorem effective_family (e : z ≠ 0) (d : |z| ≤ zLimit w α A γ J B) :
    Family P.scalarGrid (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J)
      (multiplicity k*8) 3 (freeRadius w α A γ J B) (variationBound w α A γ J)
      (matrix (P.effective w D G z V)) := by
  have c := (tolerance_pos bB w α A γ J).le
  have q := P.verify_frames V w s₀ p lγ (σ := 1) (by simp) cells bB b₀ size small
  have b := b₀.mono (small.trans (curvatureLimit_le _ _ _ _ _ _))
  obtain ⟨hz,h₀,h₁,_⟩ := small_bills bB d
  have hu : ‖(0 : P.Scalar → ℝ)‖ ≤ w.core := by rw [norm_zero]; exact w.core_pos.le
  have y := P.matrix_error s₀ p cells lγ b hu hz e
  have h := P.frames V w s₀ p lγ t b (P.forestWindows V) c q₁ q₂ grid hc cells bB q.1
    (Coordinates.unweight (by positivity) y)
  have z₀ : |z| * errorBound w α A + loss k (trialWidth w α A γ J B) (tolerance w α A γ J B)
      + variationBound w α A γ J * freeRadius w α A γ J B ≤ 2*Linearized.gapConstant k B/4 := by
    linarith only [h₀,h₁,(tolerance_bound bB w α A γ J).1]
  have a := (P.effective_decay s₀ p cells lγ (jetBound w 2) hz e).family (lt_min p lγ)
    (P.effective_decay s₀ p cells lγ (jetBound w 3) hz e) b
    (mul_pos (by norm_num) (Linearized.gapConstant_pos k bB))
    (free_pos bB w α A γ J).le (below_core w α A γ J B) z₀ h
  rw [mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))] at a
  exact a

end KSVacuum.Haar.Forest.Rect.Mesh
