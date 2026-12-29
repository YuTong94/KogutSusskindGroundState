import KSVacuum.RectGaugeThreshold

/-!
# Stationary charts from finite-window comparisons of the classical terms alone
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
  (r : P.FrameCheck w D G σ R ε V T₀)

attribute [local irreducible] totalCost supplementCost errorBound forceBound forceLimit

include s₀ p lγ cells bB t b q₁ q₂ grid hc

include hσ in
theorem classical_basin (q : P.GoodFrame w D G σ α A γ J B V T₀) :
    ∃ y, Basin (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J)
      (multiplicity k*8) (freeRadius w α A γ J B) 3 (P.classical w D G σ V) y := by
  have c := (tolerance_pos bB w α A γ J).le
  have g₀ := Linearized.gapConstant_pos k bB
  obtain ⟨l₀,l₁⟩ := tolerance_bound bB w α A γ J
  have f := P.force_estimate V w s₀ p cells lγ t b T₀ c q.2
  have h := P.classicalFrames V w s₀ p lγ t b T₀ c q₁ q₂ grid hc cells bB q.1
  refine P.classical_stationary_of_frames s₀ p lγ cells bB hσ b ?_ h ?_
  · linarith only [l₀,g₀]
  exact f.trans (l₁.trans (half_le_self (limit_pos bB w α A γ J).le))

theorem effective_basin (q : P.GoodFrame w D G 1 α A γ J B V T₀)
    (e : z ≠ 0) (d : |z| ≤ zLimit w α A γ J B) :
    ∃ y, Basin (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J)
      (multiplicity k*8) (freeRadius w α A γ J B) 3 (P.effective w D G z V) y := by
  have c := (tolerance_pos bB w α A γ J).le
  obtain ⟨l₀,l₁⟩ := tolerance_bound bB w α A γ J
  obtain ⟨hz,h₀,_,h₁⟩ := small_bills bB d
  have hu : ‖(0 : P.Scalar → ℝ)‖ ≤ w.core := by rw [norm_zero]; exact w.core_pos.le
  have f := P.force_estimate V w s₀ p cells lγ t b T₀ c q.2
  have a := P.force_error s₀ p cells lγ b hu hz e
  have y := P.matrix_error s₀ p cells lγ b hu hz e
  have h := P.frames V w s₀ p lγ t b T₀ c q₁ q₂ grid hc cells bB q.1
    (Coordinates.unweight (by positivity) y)
  refine P.stationary_of_frames s₀ p lγ cells bB e d b ?_ h ?_
  · linarith only [h₀,l₀]
  have t := norm_le_norm_sub_add (Coordinates.force (P.effective w D G z V) 0)
    (Coordinates.force (P.classical w D G 1 V) 0)
  exact t.trans ((add_le_add (a.trans h₁) (f.trans l₁)).trans_eq (add_halves _))

end KSVacuum.Haar.Forest.Rect.Mesh
