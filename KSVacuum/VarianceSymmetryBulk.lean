import KSVacuum.VarianceSymmetryTerms
import KSVacuum.VarianceSymmetryInputs
import KSVacuum.RectBulkParameters
import KSVacuum.RectResponseCovariance

/-!
# Gauge invariance of the actual rectangular variance polynomial through degree three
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

theorem bulk_regularity :
    ∃ a, Perturbed.Variance.Data a (P.bulkInputs w α A γ J B D G V) := by
  have h := P.classical_well V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB b₀ size small
  obtain ⟨hf,ha⟩ := P.polynomial_regularity V w s₀ p lγ cells b₀ small
  exact ⟨_,h.regular_inputs (free_pos bB w α A γ J) (cube_limit ..) hf ha⟩

include s₁

theorem bulk_inputs_frame (i : ℕ) :
    P.bulkInputs w α A γ J B D G V i =ᶠ[𝓝 0]
      P.bulkInputs w α A γ J B D G (changeFrame V H) i ∘ P.colourFrame H := by
  have b₁ := (curvature_frame H).mpr b₀
  have b := b₀.mono (small.trans (curvatureLimit_le ..))
  have h := P.classical_well V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB b₀ size small
  have h' := P.classical_well (changeFrame V H) w s₀ p lγ t (σ := 1) (by simp)
    q₁ q₂ grid hc cells bB b₁ size small
  have hf := (P.polynomial_regularity V w s₀ p lγ cells b₀ small).1
  have hg := (P.polynomial_regularity (changeFrame V H) w s₀ p lγ cells b₁ small).1
  have e := P.classical_covariant H V w s₀ p lγ t (σ := 1) (by simp)
    q₁ q₂ grid hc cells bB b₀ size small
  have a : ‖P.stationaryAt w α A γ J B (P.classical w D G 1 V)‖ < w.free/2 :=
    h.half.trans_lt (div_lt_div_of_pos_right ((below_core ..).trans_lt w.core_lt) zero_lt_two)
  have y := continuous_norm.continuousAt.eventually (gt_mem_nhds a)
  unfold bulkInputs
  refine inputs_germ (T := P.colourFrame H) h h' (free_pos bB w α A γ J) (cube_limit ..)
    hf hg e ?_ (P.orthogonal H) i ?_
  · filter_upwards [y] with x hx
    simp only [classical,Function.comp_apply,fiberEnergy,P.bundle_colour,
      P.fields_frame H V w (P.bundle x) b (by rwa [P.bundle_norm]),classical_frame _ _ s₀ p t cells lγ]
  filter_upwards [y] with x hx
  exact (P.lower_frame H V w s₀ p b x s₁ hx i).symm

theorem bulk_coeff_frame (s r : ℕ) :
    coeff (P.bulkInputs w α A γ J B D G V) s r =ᶠ[𝓝 0]
      coeff (P.bulkInputs w α A γ J B D G (changeFrame V H)) s r ∘ P.colourFrame H := by
  obtain ⟨p₀, hp⟩ := P.bulk_regularity (changeFrame V H) w s₀ p lγ t q₁ q₂ grid hc cells bB
    ((curvature_frame H).mpr b₀) size small
  have q : Orthogonal (P.colourFrame H) := P.orthogonal H
  have e := P.bulk_inputs_frame H V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b₀ size small
  exact q.coeff_germ hp (m := r) (fun i _ => e i) s r le_rfl

theorem bulk_polynomial_frame (z : ℝ) :
    polynomial (P.bulkInputs w α A γ J B D G V) z =
      polynomial (P.bulkInputs w α A γ J B D G (changeFrame V H)) z := by
  obtain ⟨p₀, hp⟩ := P.bulk_regularity (changeFrame V H) w s₀ p lγ t q₁ q₂ grid hc cells bB
    ((curvature_frame H).mpr b₀) size small
  have q : Orthogonal (P.colourFrame H) := P.orthogonal H
  have e := P.bulk_inputs_frame H V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB b₀ size small
  exact q.polynomial_germ hp (fun i _ => e i) z

end KSVacuum.Haar.Forest.Rect.Mesh
