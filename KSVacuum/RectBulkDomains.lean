import KSVacuum.RectBulkParameters

/-!
# The entire regular integration domain and the fixed cube satisfy the nested hypotheses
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
open Perturbed.Variance
variable {ρ τ D₀ L₀ : ℝ} (hρ : 0 < ρ) (ready : Ready w α A γ J B ρ z)
  (room : FitsWindow n m l (marginDepth w α A γ J B z))
  (curv : Round V (threshold ρ (k*z)))

def Sampling (w : Window k) (α A γ J B ρ L₀ z : ℝ) : Prop :=
  angleCost k * threshold ρ z ≤ cubeRadius w α A γ J B ∧
    4*(4*L₀)*z ≤ Perturbed.width (chargeWidth w α A γ J B ρ) z ∧
    Perturbed.loss z (Perturbed.width (chargeWidth w α A γ J B ρ) z) ≤ 1/2

def integrationBox (w : Window k) (α A γ J B : ℝ) :=
  closedBall (0 : P.Scalar → ℝ) (cubeRadius w α A γ J B)

attribute [local irreducible] freeRadius curvatureLimit cubeRadius chargeWidth zLimit

theorem sampling_small (L₀ : ℝ) (x : 0 < cubeRadius w α A γ J B)
    (y : 0 < chargeWidth w α A γ J B ρ) :
    Weak.small fun z => Sampling w α A γ J B ρ L₀ z := by
  have e := child_small (angleCost k * ρ) x
  apply (e.and (Perturbed.threshold (4*L₀) y)).mono
  rintro z _ _ ⟨b,j⟩
  exact ⟨by simpa only [threshold,mul_assoc] using b,j⟩

theorem sampling_uniform (α A γ J B ρ L₀ : ℝ) :
    Weak.small fun z => 0 < cubeRadius w α A γ J B → 0 < chargeWidth w α A γ J B ρ →
      Sampling w α A γ J B ρ L₀ z := by
  by_cases a : 0 < cubeRadius w α A γ J B ∧ 0 < chargeWidth w α A γ J B ρ
  · exact (sampling_small w L₀ a.1 a.2).mono fun _ _ _ e _ _ => e
  exact ⟨1/2,by norm_num,by norm_num,fun _ _ _ p q => (a ⟨p,q⟩).elim⟩

theorem nesting {x : P.Scalar → ℝ} (p : 0 < ρ) (hz : 0 < z)
    (h : P.Enclosed w V (freeRadius w α A γ J B) (threshold ρ z) x)
    (e : Sampling w α A γ J B ρ L₀ z) :
    closedBall x (Perturbed.width (tubeWidth w ρ) z) ⊆ P.tube w V (threshold ρ z) ∧
    P.tube w V (threshold ρ z) ⊆ P.integrationBox w α A γ J B ∧
    P.integrationBox w α A γ J B ⊆ closedBall x (2*cubeRadius w α A γ J B) := by
  rw [tubeWidth_eq]
  have a := h.2.1.trans (closedBall_subset_closedBall e.1)
  refine ⟨h.1,a,?_⟩
  have b := a (h.1 (mem_closedBall_self (mul_nonneg (half_pos (ballSlope_pos w)).le
    (threshold_pos p hz).le)))
  intro y hy
  rw [mem_closedBall,two_mul]
  exact (dist_triangle_right y x 0).trans (add_le_add (mem_closedBall.mp hy)
    (mem_closedBall.mp b))

end KSVacuum.Haar.Forest.Rect.Mesh
