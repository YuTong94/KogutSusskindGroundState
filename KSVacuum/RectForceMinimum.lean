import KSVacuum.RectForceScale

/-!
# Linear control of the classical minimizer and the corrected stationary displacement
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
attribute [local irreducible] totalCost supplementCost trialWidth tolerance
variable (room : FitsWindow n m l (minPeriod w α A γ J B))
  (small : δ ≤ smallRadius w α A γ J B)

include s₀ p lγ cells b₀ room small

theorem force_at_origin (hσ : |σ| ≤ 1) :
    ‖Coordinates.force (P.classical w D G σ V) 0‖ ≤ forceSlope w α A γ J * δ := by
  unfold smallRadius at small
  obtain ⟨_,u⟩ := le_min_iff.mp small
  obtain ⟨l₀,u⟩ := le_min_iff.mp u
  obtain ⟨y,z⟩ := le_min_iff.mp u
  exact P.classical_force w b₀ l₀ (room.mono (le_max_left _ _))
    (allowance_bound b₀.nonneg z) p y s₀ cells lγ hσ

include bB t q₁ q₂ grid hc

include hσ in
theorem classical_displacement :
    ∃ y, Basin (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J)
      (multiplicity k*8) (freeRadius w α A γ J B) 3 (P.classical w D G σ V) y ∧
        ‖y‖ ≤ displacementCost w α A γ J B * δ := by
  obtain ⟨y,u⟩ := P.minimum_classical V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀
    (room.mono (le_max_right _ _)) (small.trans (smallRadius_le _ _ _ _ _ _))
  have h := P.force_at_origin V w s₀ p lγ cells b₀ room small hσ
  refine ⟨y,u,u.2.1.trans ?_⟩
  rw [displacementCost,mul_assoc (scaleFactor ..)]
  exact mul_le_mul (le_abs_self _) (h.trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) b₀.nonneg)) (norm_nonneg _) (abs_nonneg _)

theorem corrected_displacement (e : z ≠ 0) (d : |z| ≤ zLimit w α A γ J B) :
    ∃ y, Basin (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J)
      (multiplicity k*8) (freeRadius w α A γ J B) 3 (P.effective w D G z V) y ∧
        ‖y‖ ≤ displacementCost w α A γ J B * δ +
          scaleFactor w α A γ J B * (|z| * forceBound w α A) := by
  obtain ⟨y,u⟩ := P.minimum_effective V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀
    (room.mono (le_max_right _ _)) (small.trans (smallRadius_le _ _ _ _ _ _)) e d
  have h := P.force_at_origin V w s₀ p lγ cells b₀ room small (σ := 1) (by simp)
  have reg := b₀.mono ((small.trans (smallRadius_le _ _ _ _ _ _)).trans
    (curvatureLimit_le _ _ _ _ _ _))
  have f := P.force_error s₀ p cells lγ reg (u := 0) (by rw [norm_zero]; exact w.core_pos.le)
    (small_bills bB d).1 e
  have w₀ := (norm_le_norm_sub_add (Coordinates.force (P.effective w D G z V) 0)
    (Coordinates.force (P.classical w D G 1 V) 0)).trans (add_le_add f h)
  refine ⟨y,u,u.2.1.trans ?_⟩
  rw [displacementCost,mul_assoc (scaleFactor ..),← mul_add,add_comm (|_| * δ)]
  exact mul_le_mul (le_abs_self _) (w₀.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (le_abs_self _) b₀.nonneg))) (norm_nonneg _) (abs_nonneg _)

end KSVacuum.Haar.Forest.Rect.Mesh
