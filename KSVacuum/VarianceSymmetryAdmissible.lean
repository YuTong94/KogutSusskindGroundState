import KSVacuum.VarianceSymmetryBounds

/-!
# A single positive exponent and a period-independent price for all listed output tensors
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

def finitePrice (n : ℕ) (f : ℕ → ℝ) := ∑ j ∈ range (n+1), |f j|

theorem finitePrice_nonneg (n : ℕ) (f : ℕ → ℝ) : 0 ≤ finitePrice n f :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem finitePrice_bound {j n : ℕ} (h : j ≤ n) (f : ℕ → ℝ) : f j ≤ finitePrice n f :=
  (le_abs_self _).trans
    (single_le_sum (f := fun i => |f i|) (fun _ _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le h)))

def tensorRate (μ : ℝ) := influenceExponent μ 10

theorem tensorRate_pos {μ : ℝ} (p : 0 < μ) : 0 < tensorRate μ := by
  unfold tensorRate influenceExponent
  positivity

theorem tensorRate_le {μ : ℝ} (p : 0 < μ) {d : ℕ} (hd : d ≤ 10) :
    tensorRate μ ≤ 2*influenceExponent μ d := by
  have h : tensorRate μ ≤ influenceExponent μ d := by
    unfold tensorRate influenceExponent
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact div_le_div_of_nonneg_left p.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hd)
  exact h.trans (le_mul_of_one_le_left ((tensorRate_pos p).le.trans h) (by norm_num))

def tensorPrice (k : ℕ) (R δ μ E : ℝ) (K : ℕ → ℕ → ℝ) :=
  finitePrice 4 fun j => finitePrice 10 fun d =>
    |(k:ℝ)/(k:ℝ)^j| * treePrice (jetRadius R δ) μ E (K j) (tensorRate μ) d

theorem tensorPrice_bound {k j d : ℕ} {R δ μ E : ℝ} {K : ℕ → ℕ → ℝ}
    (hj : j ≤ 4) (hd : d ≤ 10) :
    |(k:ℝ)/(k:ℝ)^j| * treePrice (jetRadius R δ) μ E (K j) (tensorRate μ) d ≤
      tensorPrice k R δ μ E K := by
  unfold tensorPrice
  exact (finitePrice_bound hd (fun d =>
    |(k:ℝ)/(k:ℝ)^j| * treePrice (jetRadius R δ) μ E (K j) (tensorRate μ) d)).trans
      (finitePrice_bound hj _)

open Atlas StarBlock Atlas.ArrayChart
open TreeChart TreeChart.Series Hessian.Coordinates
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
open Perturbed.Variance
variable {k n m l N M T : ℕ}
variable (P : Mesh k N M T n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (w : Window k)
variable {d : ℕ} {g f : Uneven.AxisMap d} {c α γ J A : ℝ}
  {D : Responses g f c} {G : Entries} (s₀ : Series.Admissible G α A) (p : 0 < α)
  (lγ : 0 < γ) (t : ClassicalSymmetry G) (s₁ : LowerSymmetry G)
variable {B β : ℝ} {X Y : ℕ} (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
variable {δ : ℝ} (b₀ : Curvature V δ)
  (size : FitsWindow n m l (depthAt w α A γ J B))
  (small : δ ≤ curvatureLimit w α A γ J B)
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow
variable (L j r : ℕ) (v : Energy.Lattice)
open Perturbed.Variance.Roots
variable {R μ E : ℝ} {K : ℕ → ℕ → ℝ}
variable (e : P.ParentBounds w α A γ J B D G R δ μ E K) (fit : FitsWindow n m l L)
include e fit

theorem rescaledJets_admissible :
    Series.Admissible (P.rescaledJets w α A γ J B D G L) (tensorRate μ) (tensorPrice k R δ μ E K) := by
  intro i d h _
  obtain ⟨hi,hd⟩ := h.orders
  have a : 0 < d := (show 0 < 2 by decide).trans_le h.1
  exact controlled_increase
    (P.rescaledJets_controlled w L i d e fit hi a (tensorRate_pos e.rate).le (tensorRate_le e.rate hd))
    (tensorPrice_bound hi hd)

end KSVacuum.Haar.Forest.Rect.Mesh
