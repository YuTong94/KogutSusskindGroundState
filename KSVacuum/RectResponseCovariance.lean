import KSVacuum.RectResponseRotation

/-!
# Covariance of the stationary parent-to-child map under the full lattice gauge group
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

include s₀ p lγ cells bB b₀ size small t q₁ q₂ grid hc hσ

theorem classical_covariant :
    P.stationaryAt w α A γ J B (P.classical w D G σ (changeFrame V H)) =
      P.colourFrame H (P.stationaryAt w α A γ J B (P.classical w D G σ V)) := by
  have b₁ := (curvature_frame H).mpr b₀
  have v₀ := P.classical_well V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size small
  have w₀ := P.classical_well (changeFrame V H) w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₁ size small
  have s := small.trans (curvatureLimit_le _ _ _ _ _ _)
  refine v₀.transform w₀ (P.colourFrame H) (P.colourFrame (fun x => (H x)⁻¹))
    (fun x h => P.rotate_half H V w s₀ p cells lγ t (b₀.mono s) x σ (below_core ..) h) ?_
  intro x h
  have f₀ := P.rotate_half (fun z => (H z)⁻¹) (changeFrame V H) w s₀ p cells lγ t
    (b₁.mono s) x σ (below_core ..) h
  rwa [reverse_frame] at f₀

theorem fields_covariant :
    P.fields w (changeFrame V H)
        (P.bundle (P.stationaryAt w α A γ J B (P.classical w D G σ (changeFrame V H)))) =
      changeFrame (P.fields w V (P.bundle (P.stationaryAt w α A γ J B (P.classical w D G σ V))))
        (P.rootFrame H) := by
  rw [P.classical_covariant H V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size small,P.bundle_colour]
  apply P.fields_frame H V w _ (b₀.mono (small.trans (curvatureLimit_le _ _ _ _ _ _)))
  have v₀ := P.classical_well V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size small
  rw [P.bundle_norm,stationaryAt]
  exact v₀.half.trans_lt (div_lt_div_of_pos_right ((below_core ..).trans_lt w.core_lt) zero_lt_two)

end KSVacuum.Haar.Forest.Rect.Mesh
