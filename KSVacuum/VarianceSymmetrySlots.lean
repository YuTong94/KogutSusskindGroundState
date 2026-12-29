import KSVacuum.VarianceSymmetryLimit
import KSVacuum.VarianceSymmetryPermutation
import KSVacuum.VarianceSymmetryProfiles
import KSVacuum.VarianceRootProfileCost

/-!
# Permutation symmetry of all finite angle derivatives of the actual parent orders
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
open Perturbed.Variance.Roots
attribute [local irreducible] totalCost supplementCost forceLimit tolerance curvatureLimit chartRadius
attribute [local irreducible] childPrice parentPrice higherPrice parentProfilePrice
include s₀ p lγ t q₁ q₂ grid hc cells bB size

theorem orderChart_smooth (hj : j ≤ 4) :
    ContDiffAt ℝ ∞ (P.orderChart w α A γ J B D G j v) 0 := by
  have b : ∀ i ≤ 3, ∀ x : Vert n m l, ∀ Z, ‖Z‖ ≤ chartRadius w α A γ J B/2 →
      Costed (parentProfilePrice w α A γ J B) Z (P.parentProfile w α A γ J B D G 1 i x) := by
    intro i hi x Z hZ
    exact P.parentProfile_cost x 1 w s₀ p lγ t q₁ q₂ grid hc cells bB (trivial n m l) size
      (half_pos (curvatureLimit_pos bB w α A γ J)).le hZ hi
  have a := P.grouped_order_cost w s₀ p lγ t q₁ q₂ grid hc cells bB size j b hj
    (project n m l v) 0 (by rw [norm_zero]; exact half_pos (chartRadius_pos bB w α A γ J))
  have e : P.orderChart w α A γ J B D G j (root (project n m l v)) =
      P.orderChart w α A γ J B D G j v := by
    funext Z
    rw [orderChart,orderChart,root_projects]
  rw [e] at a
  exact a.smooth

theorem rescaledJets_permutation (hj : j ≤ 4) (q : Slots r) (σ : Equiv.Perm (Fin r)) :
    P.rescaledJets w α A γ J B D G L j r v (q ∘ σ) =
      P.rescaledJets w α A γ J B D G L j r v q :=
  congrArg (fun x => (k:ℝ)/(k:ℝ)^j * x)
    (jetTensor_permute (treePick n m l L) (P.orderChart w α A γ J B D G j) v
      ((P.orderChart_smooth w s₀ p lγ t q₁ q₂ grid hc cells bB size j v hj).of_le (by simp)) q σ)

theorem rescaledJets_slots :
    SlotSymmetry (P.rescaledJets w α A γ J B D G L) :=
  fun i r h _ v => P.rescaledJets_permutation w s₀ p lγ t q₁ q₂ grid hc cells bB size
    L i r v h.orders.1

end KSVacuum.Haar.Forest.Rect.Mesh
