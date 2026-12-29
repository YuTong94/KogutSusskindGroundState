import KSVacuum.RectHomotopyControl

/-!
# Uniform derivatives of each integrated root of the stationary path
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
open Perturbed.Variance.Roots
variable {τ H₀ : ℝ} {F : Coefficient r} (hF : Controlled F τ H₀) (hp : 0 < τ)

attribute [local irreducible] graphPrice pathPrice jointPrice

def pathFunction (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) (x : Vert N M T) (X : Edge n m l → Color) :=
  P.pathRoot w α A γ J B D G (shiftedParent V X) x

def higherPrice (w : Window k) (α A γ J B : ℝ) (n : ℕ) :=
  ∑ r ∈ Icc 3 10, pathPrice w α A γ J B α A r n

include s₀ p lγ cells bB size t q₁ q₂ grid hc b₀ sδ

include hX hσ in
theorem path_cost :
    Costed (higherPrice w α A γ J B) X₀
      (fun X => P.pathFunction w α A γ J B D G V x X σ) := by
  refine Costed.finsetSum (Icc 3 10) (K := pathPrice w α A γ J B α A)
    (f := fun r X => P.traceRoot w α A γ J B D G V x (G 0 r) X σ) ?_
  intro r hr
  obtain ⟨a,c⟩ := mem_Icc.mp hr
  exact P.trace_cost x V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size sδ hX
    (s₀ 0 r (by unfold Local.Listed; omega) (by simp; omega)) p

include hX hs in
theorem path_smooth (i : ℕ) :
    ContDiffAt ℝ i (P.pathFunction w α A γ J B D G V x).uncurry (X₀,σ) := by
  refine ContDiffAt.sum (s := Icc 3 10)
    (f := fun r => (P.traceRoot w α A γ J B D G V x (G 0 r)).uncurry) ?_
  intro r hr
  obtain ⟨a,c⟩ := mem_Icc.mp hr
  exact P.trace_smooth x V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size sδ hX hs
    (s₀ 0 r (by unfold Local.Listed; omega) (by simp; omega)) p i

theorem path_integrated (a : ‖X₀‖ < chartRadius w α A γ J B) :
    Costed (higherPrice w α A γ J B) X₀
      (meanPath (P.pathFunction w α A γ J B D G V x)) := by
  let S := ball (0 : Edge n m l → Color) (chartRadius w α A γ J B)
  have y : X₀ ∈ S := mem_ball_zero_iff.mpr a
  have u (Z : Edge n m l → Color) (e : Z ∈ S) (s : ℝ) (h : s ∈ Set.Ioo (0:ℝ) 1) :=
    P.path_smooth x V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size sδ
      (mem_ball_zero_iff.mp e).le h
  have v (Z : Edge n m l → Color) (e : Z ∈ S) (s : ℝ) (h : s ∈ Set.Ioo (0:ℝ) 1) :=
    (P.path_cost x V w s₀ p lγ t ((abs_of_pos h.1).trans_le h.2.le)
      q₁ q₂ grid hc cells bB b₀ size sδ (mem_ball_zero_iff.mp e).le).bound
  exact ⟨contDiffAt_infty.mpr (mean_smooth isOpen_ball y u v),mean_bound isOpen_ball y u v⟩

end KSVacuum.Haar.Forest.Rect.Mesh
