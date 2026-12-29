import KSVacuum.RectHomotopyPath

/-!
# Distributing the homotopy only after taking the stationary value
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

def higherAt (w : Window k) (G : Entries) (V : Edge n m l → GroupQ) (x : Vert N M T)
    (u : P.Scalar → ℝ) :=
  ∑ i ∈ Icc 3 10, P.rootAction w (G 0 i) V x u

theorem higherAt_sum :
    P.higherFiber w G V u = ∑ x, P.higherAt w G V x u := by
  unfold higherFiber higher Series.term higherAt rootAction
  exact sum_comm

def pathRoot (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) (x : Vert N M T) (s : ℝ) :=
  P.higherAt w G V x (P.stationaryPath w α A γ J B D G V s)

def childValue (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) (x : Vert N M T) :=
  (∑ i, D.value (root x) (datum (root x) (P.saddleField w α A γ J B D G 0 V) i)) +
    ∫ s in (0:ℝ)..1, P.pathRoot w α A γ J B D G V x s

include s₀ p b in
theorem higherAt_cont (h : R ≤ w.core) :
    ContinuousOn (P.higherAt w G V x) (closedBall 0 R) := by
  intro y hy
  have a := (mem_closedBall_zero_iff.mp hy).trans h
  apply ContinuousAt.continuousWithinAt
  apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 1)
  apply ContDiffAt.sum (f := fun i => P.rootAction w (G 0 i) V x)
  intro i hi
  obtain ⟨v,u⟩ := mem_Icc.mp hi
  have l := s₀ 0 i (by unfold Local.Listed; omega) (by simp; omega)
  exact (P.root_smooth x w (jetBound w 1) b a l p (tensor_nonneg l))

include s₀ p lγ cells bB b₀ small q₁ q₂ t grid hc size

theorem pathRoot_cont : ContinuousOn (P.pathRoot w α A γ J B D G V x) (Set.Icc (0:ℝ) 1) := by
  have a := P.minimizing_path V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small
  have q := b₀.mono (small.trans (curvatureLimit_le ..))
  exact (P.higherAt_cont x V w s₀ p q (below_core w α A γ J B)).comp a.continuous a.mem

theorem rooted_value :
    P.leadingValue w α A γ J B D G V = ∑ x, P.childValue w α A γ J B D G V x := by
  have r (x : Vert N M T) (_ : x ∈ univ) :
      IntervalIntegrable (P.pathRoot w α A γ J B D G V x) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact P.pathRoot_cont x V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small
  rw [P.stationary_value V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small]
  unfold childValue classicalPart
  rw [sum_add_distrib,← intervalIntegral.integral_finsetSum r,Finset.sum_comm]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  exact P.higherAt_sum V w (P.stationaryPath w α A γ J B D G V s)

end KSVacuum.Haar.Forest.Rect.Mesh
