import KSVacuum.VarianceSymmetryRaw
import KSVacuum.VarianceSymmetryBranch
import KSVacuum.VarianceRootBulk

/-!
# Gauge covariance of each rectangular heat-flow root and each of its scalar coefficients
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

attribute [local irreducible] totalCost supplementCost forceLimit tolerance
include s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small
open Perturbed.Variance.Roots
include s₁

theorem root_inputs_frame (j : P.BulkRoot) (i : ℕ) (hi : i ≤ 3) :
    P.bulkRootInputs w α A γ J B D G V j i =ᶠ[𝓝 0]
      P.bulkRootInputs w α A γ J B D G (changeFrame V H) j i ∘ P.colourFrame H := by
  have b₁ := (curvature_frame H).mpr b₀
  have h := P.classical_well V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB b₀ size small
  have h' := P.classical_well (changeFrame V H) w s₀ p lγ t (σ := 1) (by simp)
    q₁ q₂ grid hc cells bB b₁ size small
  have hf := (P.polynomial_regularity V w s₀ p lγ cells b₀ small).1
  have hg := (P.polynomial_regularity (changeFrame V H) w s₀ p lγ cells b₁ small).1
  have e := P.classical_covariant H V w s₀ p lγ t (σ := 1) (by simp)
    q₁ q₂ grid hc cells bB b₀ size small
  obtain ⟨u,v⟩ := P.raw_stationary_germ H V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b₀ size small
  rw [P.colour_blocks] at e u v ⊢
  unfold bulkRootInputs
  exact pull_germ (P.residualFrame H) h h' (free_pos bB w α A γ J) (cube_limit ..)
    hf hg e u (P.residual_orthogonal H) (fun a i _ => v a i) j i hi

variable (hs : P.BulkSplit w α A γ J B D G V)
  (hs' : P.BulkSplit w α A γ J B D G (changeFrame V H))
include hs hs'

theorem root_coefficient_frame (j : P.BulkRoot) (i : ℕ) (hi : i ≤ 3) :
    P.bulkRootCoefficient w α A γ J B D G V j i =
      P.bulkRootCoefficient w α A γ J B D G (changeFrame V H) j i := by
  have q : Orthogonal (P.colourFrame H) := P.orthogonal H
  have e := P.bulk_inputs_frame H V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b₀ size small
  have u := P.root_inputs_frame H V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b₀ size small j
  have a := q.part_germ (Split.data hs') (Split.valid hs' j) (fun i _ => e i) u
    (Split.data hs) (Split.valid hs j) i hi
  simpa only [bulkRootCoefficient,Function.comp_apply,map_zero] using a.eq_of_nhds

theorem root_value_frame (j : P.BulkRoot) (z : ℝ) :
    P.bulkRootValue w α A γ J B D G V j z =
      P.bulkRootValue w α A γ J B D G (changeFrame V H) j z := by
  have q : Orthogonal (P.colourFrame H) := P.orthogonal H
  exact q.split_germ hs' hs (P.root_inputs_frame H V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b₀ size small) j z

end KSVacuum.Haar.Forest.Rect.Mesh
