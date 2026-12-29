import KSVacuum.VarianceSymmetryAction
import KSVacuum.VarianceRootExteriorAdvance

/-!
# Comparing extracted scalars over a common fundamental region
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series
open Uneven.Slab.Elliptic.Exhaustion hiding origin
open Energy.Flow Perturbed.Variance.Roots
variable {k N M T n m l N' M' T' n' m' l' H I K a b d : ℕ}
variable (P₀ : Mesh k H I K a b d) (P : Mesh k N M T n m l) (Q : Mesh k N' M' T' n' m' l')
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable [NeZero n'] [NeZero m'] [NeZero l'] [NeZero N'] [NeZero M'] [NeZero T']
variable [NeZero a] [NeZero b] [NeZero d] [NeZero H] [NeZero I] [NeZero K]
variable (w : Window k) {r X Y : ℕ} {g f : Uneven.AxisMap r}
  {c α A γ J B β z δ E : ℝ} {R : ℕ}
  {D : Responses g f c} {G : Entries} (s₀ : Series.Admissible G α A) (p : 0 < α)
  (lγ : 0 < γ) (t : ClassicalSymmetry G)
  (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y) (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
  (size : FitsWindow n m l (depthAt w α A γ J B))

attribute [local irreducible] totalCost supplementCost forceLimit tolerance curvatureLimit

/-- Retain the base torus normalization and evaluate its rooted sum at the given period. -/
def repeatedScalar (w : Window k) (α A γ J B : ℝ) (D : Responses g f c) (G : Entries) (z : ℝ) :=
  Fintype.card P₀.Scalar / 2 * log (2*π*z) - ∑ x : Vert a b d,
    P.parentCubic w α A γ J B D G 1 z (project n m l (root x))

include s₀ p lγ t q₁ q₂ grid hc cells bB size in
theorem repeatedScalar_self (z : ℝ) :
    P.repeatedScalar P w α A γ J B D G z = P.extractedScalar w α A γ J B D G z := by
  have u := P.physical_split 1 w s₀ p lγ t q₁ q₂ grid hc cells bB (trivial n m l) size
    (curvatureLimit_pos bB w α A γ J).le
  simp only [repeatedScalar,root_projects,extractedScalar,u.parent_cubic]

theorem repeatedScalar_estimate (hz : 0 < z) (uz : z ≤ 1)
    (h : ∀ (v : Energy.Lattice) (i : ℕ), i ≤ 3 →
      |P.parentCoefficient w α A γ J B D G 1 i (project n m l v) -
        Q.parentCoefficient w α A γ J B D G 1 i (project n' m' l' v)| ≤ E * exp (-δ * R)) :
    |P₀.repeatedScalar P w α A γ J B D G z - P₀.repeatedScalar Q w α A γ J B D G z| ≤
      4*|E| * Fintype.card (Vert a b d) / z * exp (-δ * R) := by
  have u (x : Vert a b d) :
      |P.parentCubic w α A γ J B D G 1 z (project n m l (root x)) -
        Q.parentCubic w α A γ J B D G 1 z (project n' m' l' (root x))| ≤
        4*|E| * exp (-δ * R) := by
    unfold parentCubic
    refine sum_four_difference (n := 3) le_rfl (abs_nonneg _) (exp_pos _).le ?_
    intro i hi
    rw [mem_range] at hi
    rw [← mul_sub,abs_mul,abs_of_pos (pow_pos hz i)]
    apply (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hz.le uz)).trans
    exact (h (root x) i (by omega)).trans (mul_le_mul_of_nonneg_right
      (le_abs_self _) (exp_pos _).le)
  unfold repeatedScalar
  rw [sub_sub_sub_cancel_left,abs_sub_comm,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun x _ => u x).trans
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,mul_comm _ (4*|E|)]
  exact mul_le_mul_of_nonneg_right (le_div_self (by positivity) hz uz) (exp_pos _).le

end KSVacuum.Haar.Forest.Rect.Mesh
