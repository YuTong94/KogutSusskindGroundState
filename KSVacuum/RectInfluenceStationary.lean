import KSVacuum.RectInfluenceEntries

/-!
# Every fixed derivative of either stationary point decays in all its input labels
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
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

include s₀ p lγ cells bB b₀ size sδ t q₁ q₂ grid hc

include hσ in
theorem classical_influence :
    Influence (P.location i) (chartRadius w α A γ J B) (influenceRate w α A γ J B)
      |2 * classicalBound w α A γ J 1 * relaxation w α A γ J B| (minimizerCost w α A γ J B)
      (fun X => P.stationaryAt w α A γ J B (P.classical w D G σ (shiftedParent V X)) i) := by
  have u (X) (h : ‖X‖ ≤ chartRadius w α A γ J B) := P.classical_control V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size sδ h
  have p₀ := P.influence_positive V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size
    (sδ.trans (half_le_self (curvatureLimit_pos bB w α A γ J).le))
  refine ⟨chartRadius_pos bB w α A γ J,p₀,abs_nonneg _,
    fun X h j => contDiffAt_pi.mp ((u X h).smooth.1 j) i,?_,?_⟩
  · intro X h j q
    exact (projection_bound i ((u X h).smooth.1 j)).trans ((u X h).bound j q)
  intro S Z h
  have v₀ := (chart_admission V w bB b₀ sδ h).self_of_nhds
  have h' := inside_chart _ (keep_norm (P.location i) S) h
  have w₀ := (chart_admission V w bB b₀ sδ h').self_of_nhds
  have g₀ := P.classical_exterior (shiftedParent V Z) w s₀ p lγ t hσ q₁ q₂ grid hc cells bB
    v₀ i size le_rfl _ w₀ (keep_agree (P.location i) S V Z)
  rw [mul_right_comm,neg_mul] at g₀
  rw [Real.norm_eq_abs]
  exact g₀.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)

theorem corrected_influence (e : z ≠ 0) (dz : |z| ≤ zLimit w α A γ J B) :
    Influence (P.location i) (chartRadius w α A γ J B) (influenceRate w α A γ J B)
      |2 * actionBound w 1 α A γ J * relaxation w α A γ J B| (correctedCost w α A γ J B)
      (fun X => P.stationaryAt w α A γ J B (P.effective w D G z (shiftedParent V X)) i) := by
  have u (X) (h : ‖X‖ ≤ chartRadius w α A γ J B) := P.corrected_control V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size sδ h e dz
  have p₀ := P.influence_positive V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size
    (sδ.trans (half_le_self (curvatureLimit_pos bB w α A γ J).le))
  refine ⟨chartRadius_pos bB w α A γ J,p₀,abs_nonneg _,
    fun X h j => contDiffAt_pi.mp ((u X h).smooth.1 j) i,?_,?_⟩
  · intro X h j q
    exact (projection_bound i ((u X h).smooth.1 j)).trans ((u X h).bound j q)
  intro S Z h
  have v₀ := (chart_admission V w bB b₀ sδ h).self_of_nhds
  have h' := inside_chart _ (keep_norm (P.location i) S) h
  have w₀ := (chart_admission V w bB b₀ sδ h').self_of_nhds
  have g₀ := P.effective_exterior (shiftedParent V Z) w s₀ p lγ t q₁ q₂ grid hc cells bB
    v₀ i size le_rfl _ w₀ (keep_agree (P.location i) S V Z) e dz
  rw [mul_right_comm,neg_mul] at g₀
  rw [Real.norm_eq_abs]
  exact g₀.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)

end KSVacuum.Haar.Forest.Rect.Mesh
