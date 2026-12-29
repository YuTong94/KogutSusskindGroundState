import KSVacuum.VarianceSymmetryRescale

/-!
# Combining the five distinct Taylor degrees and the error of the assigned quadratic form
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

def orderLoss (z : ℝ) (ε : ℕ → ℝ) :=
  ε 0 / z + ∑ i ∈ range 4, z^i * ε (i+1)

def cellLoss (k : ℕ) (z Q : ℝ) (ε : ℕ → ℝ) := orderLoss z ε + Q / (k*z)

theorem order_loss {F U ε : ℕ → ℝ} {z : ℝ} (h : 0 ≤ z) (H : ℝ)
    (e : ∀ j ≤ 4, |F j - U j| ≤ ε j) :
    |(F 0 / z - H + ∑ i ∈ range 4, z^i * F (i+1)) -
      (U 0 / z - H + ∑ i ∈ range 4, z^i * U (i+1))| ≤ orderLoss z ε := by
  rw [add_sub_add_comm,show F 0 / z - H - (U 0 / z - H) = (F 0-U 0)/z by ring,
    ← sum_sub_distrib]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_of_nonneg h]
    exact div_le_div_of_nonneg_right (e 0 (by decide)) h
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg h i)]
  exact mul_le_mul_of_nonneg_left (e (i+1) (mem_range.mp hi)) (pow_nonneg h i)

theorem absolute_card {I : Type} [Fintype I] {f : I → ℝ} {c : ℝ} (h : ∀ i, |f i| ≤ c) :
    |∑ i, f i| ≤ Fintype.card I * c :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => h i)).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul]))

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
variable {d' : ℕ} {g' f' : Uneven.AxisMap d'} {c' : ℝ}
  (D' : Responses g' f' c') (z : ℝ)
variable {ε : ℕ → ℝ} {Q : ℝ} (hz : 0 ≤ z)
  (a : ∀ j ≤ 4, ∀ x : Vert n m l,
    |P.parentOrder w α A γ J B D G V j x - P.parentTaylor w α A γ J B D G L j (root x) V| ≤ ε j)
  (q : ∀ x : Vert n m l, |P.quadraticGap w α A γ J B D G L D' (root x) V| ≤ Q)
include hz a in
theorem parentTaylor_bound (x : Vert n m l) :
    |P.parentExpansion w α A γ J B D G V z x -
      P.parentTaylorValue w α A γ J B D G L z (root x) V| ≤ orderLoss z ε := by
  rw [parentExpansion,parentTaylorValue,root_projects,parentCubic]
  exact order_loss (F := fun j => P.parentOrder w α A γ J B D G V j x)
    (U := fun j => P.parentTaylor w α A γ J B D G L j (root x) V)
    hz (P.parentGaussian z x) (fun j hj => a j hj x)

include hz q in
theorem quadraticGap_bound :
    |((k:ℝ)*z)⁻¹ * ∑ x : Vert n m l, P.quadraticGap w α A γ J B D G L D' (root x) V| ≤
      Fintype.card (Vert n m l) * (Q / (k*z)) := by
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((k:ℝ)*z)⁻¹)]
  exact (mul_le_mul_of_nonneg_left (absolute_card q) (by positivity)).trans_eq (by ring)

end KSVacuum.Haar.Forest.Rect.Mesh
