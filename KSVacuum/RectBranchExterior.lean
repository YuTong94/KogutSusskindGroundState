import KSVacuum.RectBranchUniform
import KSVacuum.HessianChartExterior

/-!
# Exponential exterior estimates for all fixed orders of the stationary maps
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
variable {X₀ : Edge n m l → Color}
variable (strict : δ < curvatureLimit w α A γ J B)
variable (sδ : δ ≤ curvatureLimit w α A γ J B/2)
  (hX : ‖X₀‖ ≤ chartRadius w α A γ J B)
variable (W : Edge n m l → GroupQ) (b₁ : Curvature W δ) {S : ℕ} (o : Agree (P.location i) S V W)

include s₀ p lγ cells bB b₀ size sδ t q₁ q₂ grid hc b₁ o

include hσ in
theorem classical_exterior_derivatives (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun X => P.stationaryAt w α A γ J B (P.classical w D G σ (shiftedParent V X)) i) 0 -
      iteratedFDeriv ℝ r (fun X => P.stationaryAt w α A γ J B (P.classical w D G σ (shiftedParent W X)) i) 0‖ ≤
        interpolated |2 * classicalBound w α A γ J 1 * relaxation w α A γ J B|
          (chartRadius w α A γ J B) (fun j => 2 * minimizerCost w α A γ J B j) r *
        Real.exp (-(influenceRate w α A γ J B*S/2^r)) := by
  have p₀ := P.influence_positive V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size
    (sδ.trans (half_le_self (curvatureLimit_pos bB w α A γ J).le))
  refine branch_exterior i (fun _ h => P.classical_control V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size sδ h)
    (fun _ h => P.classical_control W w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₁ size sδ h)
    (chartRadius_pos bB w α A γ J) (mul_nonneg p₀.le (Nat.cast_nonneg S)) (abs_nonneg _) ?_ r
  intro Z h
  have v₀ := (chart_admission V w bB b₀ sδ h).self_of_nhds
  have w₀ := (chart_admission W w bB b₁ sδ h).self_of_nhds
  have f₀ : Agree (P.location i) S (shiftedParent V Z) (shiftedParent W Z) := by
    intro a u
    rw [shiftedParent,shiftedParent,o a u]
  have g₀ := P.classical_exterior (shiftedParent V Z) w s₀ p lγ t hσ q₁ q₂ grid hc cells bB
    v₀ i size le_rfl (shiftedParent W Z) w₀ f₀
  rw [mul_right_comm,neg_mul] at g₀
  exact g₀.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)

theorem corrected_exterior_derivatives (e : z ≠ 0) (dz : |z| ≤ zLimit w α A γ J B) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun X => P.stationaryAt w α A γ J B (P.effective w D G z (shiftedParent V X)) i) 0 -
      iteratedFDeriv ℝ r (fun X => P.stationaryAt w α A γ J B (P.effective w D G z (shiftedParent W X)) i) 0‖ ≤
        interpolated |2 * actionBound w 1 α A γ J * relaxation w α A γ J B|
          (chartRadius w α A γ J B) (fun j => 2 * correctedCost w α A γ J B j) r *
        Real.exp (-(influenceRate w α A γ J B*S/2^r)) := by
  have p₀ := P.influence_positive V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size
    (sδ.trans (half_le_self (curvatureLimit_pos bB w α A γ J).le))
  refine branch_exterior i (fun _ h => P.corrected_control V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size sδ h e dz)
    (fun _ h => P.corrected_control W w s₀ p lγ t q₁ q₂ grid hc cells bB b₁ size sδ h e dz)
    (chartRadius_pos bB w α A γ J) (mul_nonneg p₀.le (Nat.cast_nonneg S)) (abs_nonneg _) ?_ r
  intro Z h
  have v₀ := (chart_admission V w bB b₀ sδ h).self_of_nhds
  have w₀ := (chart_admission W w bB b₁ sδ h).self_of_nhds
  have f₀ : Agree (P.location i) S (shiftedParent V Z) (shiftedParent W Z) := by
    intro a u
    rw [shiftedParent,shiftedParent,o a u]
  have g₀ := P.effective_exterior (shiftedParent V Z) w s₀ p lγ t q₁ q₂ grid hc cells bB
    v₀ i size le_rfl (shiftedParent W Z) w₀ f₀ e dz
  rw [mul_right_comm,neg_mul] at g₀
  exact g₀.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)

end KSVacuum.Haar.Forest.Rect.Mesh
