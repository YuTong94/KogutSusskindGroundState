import KSVacuum.VarianceSymmetryParentTaylor
import KSVacuum.VarianceRootCost

/-!
# Finite-angle Taylor bounds from uniform Fréchet derivative estimates
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Perturbed.Variance.Roots

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → ℝ} {K : ℕ → ℝ} {R : ℝ} {x : E}

theorem costed_segment (h : ∀ X, ‖X‖ < R → Costed K X F)
    (u : ‖x‖ < R) {t : ℝ} (p : t ∈ Set.Icc (0:ℝ) 1) : Costed K (t • x) F := by
  apply h
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg p.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) p.2) u

theorem directionalSum_costed (d : ℕ) (h : ∀ X, ‖X‖ < R → Costed K X F) (u : ‖x‖ < R) :
    |F x - directionalSum F d x| ≤ K (d+1) * ‖x‖^(d+1) / ((d+1).factorial : ℝ) := by
  apply segment_remainder x (fun _ ht => (costed_segment h u ht).smooth.of_le (by simp))
  intro t ht
  rw [← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ (d+1) F (t • x)).le_opNorm _).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right
    ((costed_segment h u (Set.Ioo_subset_Icc_self ht)).bound _) (by positivity)
end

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

variable {K : ℕ → ℝ} {R C Λ : ℝ}
  (hj : j ≤ 4)
  (h : ∀ X, ‖X‖ < R → Costed K X (P.orderChart w α A γ J B D G j v))
  (u : ‖boxAngles n m l v L V‖ < R)
include hj h u

theorem parentTaylor_costed :
    |P.orderChart w α A γ J B D G j v (boxAngles n m l v L V) -
      P.parentTaylor w α A γ J B D G L j v V| ≤
      K (11-2*j) * ‖boxAngles n m l v L V‖^(11-2*j) / ((11-2*j).factorial : ℝ) := by
  rw [parentTaylor_eq,show 11-2*j = 10-2*j+1 by omega]
  exact directionalSum_costed _ h u

theorem parentTaylor_cost (p : K (11-2*j) ≤ C) (q : ‖boxAngles n m l v L V‖ ≤ Λ) :
    |P.orderChart w α A γ J B D G j v (boxAngles n m l v L V) -
      P.parentTaylor w α A γ J B D G L j v V| ≤ C * Λ^(11-2*j) := by
  have a := (h _ u).nonneg (11-2*j)
  have b : (1:ℝ) ≤ ((11-2*j).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (11-2*j)
  refine (P.parentTaylor_costed V w L j v hj h u).trans ?_
  exact (div_le_self (mul_nonneg a (by positivity)) b).trans
    (mul_le_mul p (pow_le_pow_left₀ (norm_nonneg _) q _) (by positivity) (a.trans p))

end KSVacuum.Haar.Forest.Rect.Mesh
