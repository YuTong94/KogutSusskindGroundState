import KSVacuum.VarianceSymmetryPhysical
import KSVacuum.VarianceRootCells

/-!
# Gauge action after assigning every variance root to its actual parent cell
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

theorem rootField_frame (i : ℕ) (hi : i ≤ 3) (j : P.BulkRoot) :
    P.rootField w α A γ J B D G V i j =ᶠ[𝓝 0]
      P.rootField w α A γ J B D G (changeFrame V H) i j ∘ P.colourFrame H := by
  have a := (P.physical_split V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size small).split
  have a' := (P.physical_split (changeFrame V H) w s₀ p lγ t q₁ q₂ grid hc cells bB
    ((curvature_frame H).mpr b₀) size small).split
  have q : Orthogonal (P.colourFrame H) := P.orthogonal H
  exact q.part_germ (Split.data a') (Split.valid a' j)
    (fun i _ => P.bulk_inputs_frame H V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b₀ size small i)
    (P.root_inputs_frame H V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b₀ size small j)
    (Split.data a) (Split.valid a j) i hi

theorem cellField_frame (i : ℕ) (hi : i ≤ 3) (v : Vert n m l) :
    P.cellField w α A γ J B D G V i v =ᶠ[𝓝 0]
      P.cellField w α A γ J B D G (changeFrame V H) i v ∘ P.colourFrame H :=
  germ_total (P.rootsAt v)
    (a := P.rootField w α A γ J B D G V i)
    (b := fun j => P.rootField w α A γ J B D G (changeFrame V H) i j ∘ P.colourFrame H)
    (fun j _ => P.rootField_frame H V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b₀ size small i hi j)

theorem parentCoefficient_frame (i : ℕ) (hi : i ≤ 3) (v : Vert n m l) :
    P.parentCoefficient w α A γ J B D G V i v =
      P.parentCoefficient w α A γ J B D G (changeFrame V H) i v := by
  simpa only [parentCoefficient,Function.comp_apply,map_zero] using
    (P.cellField_frame H V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b₀ size small i hi v).eq_of_nhds

theorem parentCubic_frame (z : ℝ) (v : Vert n m l) :
    P.parentCubic w α A γ J B D G V z v =
      P.parentCubic w α A γ J B D G (changeFrame V H) z v := by
  unfold parentCubic
  refine sum_congr rfl fun i hi => congrArg (fun x => z^i*x) ?_
  exact P.parentCoefficient_frame H V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b₀ size small i
    (by rw [mem_range] at hi; omega) v

omit b₀ small in
theorem parentCoefficient_linear_zero (i : ℕ) (hi : i ≤ 3) (v : Vert n m l) :
    fderiv ℝ (fun X => P.parentCoefficient w α A γ J B D G (shiftedParent 1 X) i v) 0 = 0 :=
  gauge_fderiv_zero (fun W => P.parentCoefficient w α A γ J B D G W i v)
    (curvatureLimit_pos bB w α A γ J)
    (fun H W b => P.parentCoefficient_frame H W w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b size le_rfl i hi v)

end KSVacuum.Haar.Forest.Rect.Mesh
