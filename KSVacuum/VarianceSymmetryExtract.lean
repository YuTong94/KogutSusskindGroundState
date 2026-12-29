import KSVacuum.VarianceSymmetryParentTaylor
import KSVacuum.RectHomotopyFlat

/-!
# Extracting constants, the zero first derivative, and the leading quadratic parent tensor
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.Haar.Forest.Rect.Mesh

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

theorem jet_evaluation :
    evaluate (P.parentJets w α A γ J B D G L j r) v V =
      iteratedFDeriv ℝ r (P.orderChart w α A γ J B D G j v) 0
        (fun _ => boxAngles n m l v L V) / (r.factorial : ℝ) :=
  treeJet_evaluate v L V _ _

theorem jet_constant :
    evaluate (P.parentJets w α A γ J B D G L j 0) v V =
      P.parentOrder w α A γ J B D G 1 j (project n m l v) := by
  rw [P.jet_evaluation,iteratedFDeriv_zero_apply,orderChart,shifted_zero]
  simp

theorem rescaled_eval :
    evaluate (P.rescaledJets w α A γ J B D G L j r) v V =
      ((k : ℝ)/(k : ℝ)^j) * evaluate (P.parentJets w α A γ J B D G L j r) v V := by
  simp only [evaluate,Series.contribution,rescaledJets,mul_assoc,tsum_mul_left]

theorem rescaled_quadratic_equal :
    evaluate (P.rescaledJets w α A γ J B D G L 0 2) v V =
      (k : ℝ) * iteratedFDeriv ℝ 2 (P.orderChart w α A γ J B D G 0 v) 0
        (fun _ => boxAngles n m l v L V) / 2 := by
  rw [P.rescaled_eval,P.jet_evaluation,pow_zero,div_one,← mul_div_assoc]
  norm_num [Nat.factorial]

attribute [local irreducible] totalCost supplementCost forceLimit tolerance
include s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size

theorem jet_first (hj : j ≤ 4) :
    evaluate (P.parentJets w α A γ J B D G L j 1) v V = 0 := by
  rw [P.parentJets_linear w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size L j hj]
  simp [evaluate,Series.contribution]

theorem jet_separate (hj : j ≤ 4) :
    P.parentTaylor w α A γ J B D G L j v V =
      P.parentOrder w α A γ J B D G 1 j (project n m l v) +
      ∑ r ∈ Icc 2 (10-2*j), evaluate (P.parentJets w α A γ J B D G L j r) v V := by
  have e : range (10-2*j+1) = range 2 ∪ Icc 2 (10-2*j) := by
    ext d
    rw [mem_range,mem_union,mem_range,mem_Icc]
    omega
  have h : Disjoint (range 2) (Icc 2 (10-2*j)) :=
    disjoint_left.mpr fun _ a b => (mem_range.mp a).not_ge (mem_Icc.mp b).1
  rw [parentTaylor,e,sum_union h,sum_range_succ,sum_range_one,
    P.jet_constant,P.jet_first V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size L j v hj,add_zero]

theorem jet_classical :
    P.parentTaylor w α A γ J B D G L 0 v V =
      evaluate (P.parentJets w α A γ J B D G L 0 2) v V +
      ∑ r ∈ Icc 3 10, evaluate (P.parentJets w α A γ J B D G L 0 r) v V := by
  rw [P.jet_separate V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size L 0 v (by decide),parentOrder,
    P.parent_flat _ w s₀ p lγ t q₁ q₂ grid hc cells bB size,zero_add]
  rw [show Icc 2 (10-2*0) = insert 2 (Icc 3 10) from by decide,sum_insert (by decide)]

end KSVacuum.Haar.Forest.Rect.Mesh
