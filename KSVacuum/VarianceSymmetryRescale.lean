import KSVacuum.VarianceSymmetryExtract
import KSVacuum.VarianceSymmetrySeries

/-!
# The parent scalar and the rescaling z ↦ kz, retaining the quadratic discrepancy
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
variable {d' : ℕ} {g' f' : Uneven.AxisMap d'} {c' : ℝ}
  (D' : Responses g' f' c') (z : ℝ)

def quadraticGap (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (L : ℕ) (D' : Responses g' f' c') (v : Energy.Lattice)
    (V : Edge n m l → GroupQ) :=
  evaluate (P.rescaledJets w α A γ J B D G L 0 2) v V - rootQuadratic D' v V

def parentScalar (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (z : ℝ) (x : Vert n m l) :=
  P.parentCubic w α A γ J B D G 1 z x - P.parentGaussian z x

def parentTaylorValue (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (L : ℕ) (z : ℝ) (v : Energy.Lattice) (V : Edge n m l → GroupQ) :=
  P.parentTaylor w α A γ J B D G L 0 v V / z - P.parentGaussian z (project n m l v) +
    ∑ i ∈ range 4, z^i * P.parentTaylor w α A γ J B D G L (i+1) v V

theorem scale_power {s : ℝ} (h : s ≠ 0) (z r : ℝ) (j : ℕ) :
    (s*z)^j * (s/s^(j+1) * r) = z^j*r := by
  rw [mul_pow,pow_succ]
  field_simp

attribute [local irreducible] totalCost supplementCost forceLimit tolerance
include s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size

theorem parentTaylor_leading :
    P.parentTaylor w α A γ J B D G L 0 v V / z =
      ((k:ℝ)*z)⁻¹ * (evaluate (P.rescaledJets w α A γ J B D G L 0 2) v V +
        rootHigher (P.rescaledJets w α A γ J B D G L) v V) := by
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by have := P.east.large; omega)
  rw [P.jet_classical V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size L v,rootHigher]
  simp only [P.rescaled_eval,pow_zero,div_one,← mul_sum]
  rw [← mul_add]
  by_cases hz : z = 0
  · simp [hz]
  field_simp

theorem parentTaylor_lower :
    (∑ i ∈ range 4, z^i * P.parentTaylor w α A γ J B D G L (i+1) v V) =
      P.parentCubic w α A γ J B D G 1 z (project n m l v) +
      rootCorrections (P.rescaledJets w α A γ J B D G L) (k*z) v V := by
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by have := P.east.large; omega)
  rw [parentCubic,reindex_corrections,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have a : i+1 ≤ 4 := mem_range.mp hi
  rw [P.jet_separate V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size L (i+1) v a,parentOrder,mul_add]
  simp only [P.rescaled_eval,← mul_sum,scale_power hk]

end KSVacuum.Haar.Forest.Rect.Mesh
