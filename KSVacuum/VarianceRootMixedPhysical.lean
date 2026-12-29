import KSVacuum.VarianceRootRawCost
import KSVacuum.VarianceRootPullCost
import KSVacuum.VarianceRootPhysical

/-!
# The physical Morse inputs satisfy uniform mixed derivative bounds
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open StarBlock Atlas.ArrayChart
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (s : P.Star) (e : P.Residual) (j : Fin 6)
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
open Real
open Perturbed.Variance
open Perturbed.Variance.Roots
variable {F : Entries} {o : ℕ}
variable {X₀ : Edge n m l → Color}
  (sδ : δ ≤ curvatureLimit w α A γ J B/2)
  (hX : X₀ ∈ ball 0 (chartRadius w α A γ J B))
  (hY : u ∈ ball 0 (sampleClip w α A γ J B/2))


def mixedInputPrice (w : Window k) (α A γ J B : ℝ) :=
  MixedChart.pulledPrice (chartRadius w α A γ J B) (freeRadius w α A γ J B)
    (fun n => classicalBound w α A γ J (n+1)) (graphPrice w α A γ J B) (mixedRawPrice w α A)
    (multiplicity k*8) (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J) 3

attribute [local irreducible] graphPrice MixedChart.pulledPrice mixedRawPrice
  freeRadius chartRadius curvatureLimit

include s₀ p lγ cells bB b₀ size sδ t q₁ q₂ grid hc

theorem mixed_chart :
    MixedChart P.scalarGrid (chartRadius w α A γ J B) (2*min α γ)
      (Linearized.gapConstant k B) (rowCost w α A γ J) (multiplicity k*8)
      (freeRadius w α A γ J B) (variationBound w α A γ J) 3
      (fun n => classicalBound w α A γ J (n+1)) (graphPrice w α A γ J B)
      (fun x => P.classical w D G 1 (shiftedParent V x)) := by
  refine ⟨free_pos bB w α A γ J,cube_limit w α A γ J B,?_,?_,?_⟩
  · intro x hx
    have v₀ := (chart_admission V w bB b₀ sδ (mem_ball_zero_iff.mp hx).le).self_of_nhds
    exact P.classical_well _ w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB v₀ size le_rfl
  · intro x hx
    have a := P.graph_cost V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB
      b₀ size sδ (mem_ball_zero_iff.mp hx).le
    exact a.post (ContinuousLinearMap.snd ℝ _ _) snd_cost
  intro x hx u hu n
  exact P.force_classical w (jetBound w (n+1)) (b₀.mono (parent_half w sδ))
    ((mem_closedBall_zero_iff.mp hu).trans (below_core ..))
    ((mem_ball_zero_iff.mp hx).le.trans (chartRadius_lt ..).le) s₀ p cells lγ (σ := 1) (by simp)

include hX hY in
theorem mixed_input (a : P.BulkRoot) (j : ℕ) :
    Costed (mixedInputPrice w α A γ J B) (X₀,u) (fun y =>
      P.bulkRootInputs w α A γ J B D G (shiftedParent V y.1) a j y.2) := by
  have q := P.mixed_chart V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size sδ
  exact q.pulled (W := fun x => P.rawTerm w G (shiftedParent V x)) (M := mixedRawPrice w α A)
    hX (fun v i _ h => P.mixed_raw V w s₀ p (b₀.mono (parent_half w sδ))
      ((mem_closedBall_zero_iff.mp h).trans (below_core ..))
      ((mem_ball_zero_iff.mp hX).le.trans (chartRadius_lt ..).le) v i) hY a j

end KSVacuum.Haar.Forest.Rect.Mesh
