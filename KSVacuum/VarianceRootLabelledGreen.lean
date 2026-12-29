import KSVacuum.VarianceRootLabelledQuadratic
import KSVacuum.VarianceRootLabelledRoot

/-!
# Flat resolvent decay at an exponent chosen before all higher tensor bounds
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
open Jets
attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth

def flatStrength (w : Window k) (γ J : ℝ) :=
  matrixCost k γ (termCost k 2 2 γ (jetConstant w 2) (3*exp γ*J))

def flatGap (k : ℕ) (B : ℝ) := 2*Linearized.gapConstant k B

/-- The scale of the Green kernel depends only on the two-tensor and the chart.
In particular, the upper bound on all higher tensors is absent from this rate. -/
def greenRate (w : Window k) (γ J B : ℝ) :=
  decay (2*γ) (flatGap k B) (flatStrength w γ J)

def greenPrice (k : ℕ) (B : ℝ) := 2/margin (flatGap k B)

def flatExponent (w : Window k) (γ J B : ℝ) :=
  min γ (greenRate w γ J B / 6)

theorem flatGap_pos (k : ℕ) (p : 0 < B) : 0 < flatGap k B :=
  mul_pos two_pos (Linearized.gapConstant_pos k p)

theorem greenPrice_nonneg (k : ℕ) (p : 0 < B) : 0 ≤ greenPrice k B :=
  div_nonneg two_pos.le (margin_pos (flatGap_pos k p)).le

theorem flatExponent_le (w : Window k) (γ J B : ℝ) : flatExponent w γ J B ≤ γ :=
  min_le_left ..

theorem flatExponent_rate (m : α ≤ flatExponent w γ J B) : 6*α ≤ greenRate w γ J B := by
  linarith only [m.trans (min_le_right ..)]

include lγ cells bB

include P in
theorem flatExponent_pos : 0 < flatExponent w γ J B := by
  have t := tensor_bound cells lγ
  have b := P.term_decay (jetBound w 2) t lγ (tensor_nonneg t)
  have u := decay_range (mul_pos two_pos lγ) (flatGap_pos k bB) (matrixCost_nonneg k lγ b.nonneg)
  exact lt_min lγ (div_pos u.1 (by norm_num))

include s₀ p q₁ q₂ grid hc

theorem flat_localized (σ : ℝ) :
    Localized P.scalarGrid (2*γ) (flatGap k B) (flatStrength w γ J)
      (matrix (P.classical w D G σ 1) 0) := by
  have t := tensor_bound cells lγ
  have b := P.term_decay (jetBound w 2) t lγ (tensor_nonneg t)
  have v := b.hessian (u := 0) (V := 1) lγ (trivial_regular w) (by simpa using w.core_pos.le)
  have low := P.flat_lower s₀ p lγ w q₁ q₂ grid hc cells bB σ
  unfold flatStrength
  refine ⟨mul_pos two_pos lγ,flatGap_pos k bB,matrixCost_nonneg k lγ b.nonneg,?_,low⟩
  rw [P.flat_matrix_independent w s₀ p lγ q₁ q₂ grid hc cells bB σ]
  exact v

theorem flat_green (σ : ℝ) (hm : α ≤ flatExponent w γ J B) :
    GreenAt (Grid.torus n m l) P.location (6*α) (greenPrice k B)
      (matrix (P.classical w D G σ 1) 0) := by
  have a := P.flat_localized w s₀ p lγ q₁ q₂ grid hc cells bB σ
  apply GreenAt.reduce _ (flatExponent_rate w hm)
  exact ⟨greenPrice_nonneg k bB,Hessian.posdef a.positive a.gap
    (symmetric (P.flat_second_smooth w s₀ p lγ cells σ)),fun _ _ hu hv d i j =>
      a.uniform_entry hu hv d i j⟩

end KSVacuum.Haar.Forest.Rect.Mesh
