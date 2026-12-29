import KSVacuum.RectHomotopyScale
import KSVacuum.MinimumPathIntegral

/-!
# Joint regularity in the interpolation parameter and parent link angles
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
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
open Real
open Jets
variable {ε C C₀ D₀ : ℝ}

attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
open MinimumPath
open Linearized
variable (Z : Edge n m l → Color) (h : ℝ)
variable {X₀ : Edge n m l → Color}
  (sδ : δ ≤ curvatureLimit w α A γ J B/2)
  (hX : ‖X₀‖ ≤ chartRadius w α A γ J B)
  (hs : σ ∈ Set.Ioo (0:ℝ) 1)

abbrev Parameters (n m l : ℕ) := (Edge n m l → Color) × ℝ

def interpolated (w : Window k) (D : Responses g f c) (G : Entries)
    (V : Edge n m l → GroupQ) (t : Parameters n m l) :=
  P.classical w D G t.2 (shiftedParent V t.1)

include s₀ p lγ cells in
theorem interpolated_smooth (q : Curvature (shiftedParent V X₀) w.parent)
    (hu : ‖u‖ ≤ w.core) (σ : ℝ) (r : ℕ) :
    ContDiffAt ℝ r (Function.uncurry (P.interpolated w D G V)) ((X₀,σ),u) := by
  let E := Parameters n m l × (P.Scalar → ℝ)
  let W (a : ℝ) (y : E) := P.classical w D G a (shiftedParent V y.1.1) y.2
  have a (s : ℝ) : ContDiffAt ℝ r (W s) ((X₀,σ),u) := by
    have l := Jets.classical_family s₀ p cells lγ P w
      (V := fun t : P.Joint => shiftedParent V t.1) (y := fun t => P.bundle t.2)
      (P.parent_chart V u (X₀ := X₀)) (P.free_chart u) ⟨q,P.in_cube w hu⟩ s r
    exact l.comp (f := fun y : E => (y.1.1,y.2)) ((X₀,σ),u)
      ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
  have j : Function.uncurry (P.interpolated w D G V) =
      fun y : E => W 0 y + y.1.2 * (W 1 y - W 0 y) := by
    funext y
    simp only [Function.uncurry,interpolated,W,classical_split,zero_mul,one_mul,add_zero]
    ring
  rw [j]
  exact (a 0).add (contDiffAt_fst.snd.mul ((a 1).sub (a 0)))

include s₀ p lγ cells bB size t q₁ q₂ grid hc b₀ sδ hX hs

theorem joint_saddle :
    SmoothBranch (freeRadius w α A γ J B) (P.interpolated w D G V) (X₀,σ) := by
  have z : ∀ᶠ y in 𝓝 ((X₀,σ) : Parameters n m l),
      Well P.scalarGrid (2*min α γ) (Linearized.gapConstant k B) (rowCost w α A γ J)
      (multiplicity k*8) (freeRadius w α A γ J B) (variationBound w α A γ J) 3
      (P.interpolated w D G V y) := by
    filter_upwards [continuousAt_fst.eventually (chart_admission V w bB b₀ sδ hX),
      continuousAt_snd.eventually (isOpen_Ioo.eventually_mem hs)] with y hy h
    exact P.classical_well _ w s₀ p lγ t ((abs_of_pos h.1).trans_le h.2.le)
      q₁ q₂ grid hc cells bB hy size le_rfl
  apply smooth_branch (free_pos bB w α A γ J) z
  have v := z.self_of_nhds.basin.mem
  rw [mem_closedBall,dist_zero_right] at v
  exact P.interpolated_smooth V w s₀ p lγ _ cells
    ((chart_admission V w bB b₀ sδ hX).self_of_nhds.mono (curvatureLimit_le ..))
    (v.trans (below_core ..)) σ

end KSVacuum.Haar.Forest.Rect.Mesh
