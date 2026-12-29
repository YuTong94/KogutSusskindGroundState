import KSVacuum.VarianceSymmetryDeckLimit
import KSVacuum.VarianceSymmetryPhysicalCover
import KSVacuum.CoverKernelReplicaValues

/-!
# Convergence, periodicity, and bounds on the actual cover outputs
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

attribute [local irreducible] childPrice parentPrice higherPrice chartRadius
attribute [local irreducible] classicalRootCost childChangeCost parentProfilePrice
attribute [local irreducible] parentExteriorRate parentExteriorCost

variable (g₀ : RepeatingClassical N M T G) (g₁ : RepeatingLower N M T G)
open MeshTiling
attribute [local irreducible] orderRate orderPrice

def coverEntries (w : Window k) (α A γ J B : ℝ) (D : Responses g f c) (G : Entries) :=
  limitEntries atTop (P.replicatedJets w α A γ J B D G)

def coverScalar (w : Window k) (α A γ J B : ℝ) (D : Responses g f c) (G : Entries) (z : ℝ) :=
  limUnder atTop (P.replicatedScalar w α A γ J B D G z)

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem self_tiling : MeshTiling P P :=
  ⟨⟨dvd_refl _,dvd_refl _,dvd_refl _⟩,⟨dvd_refl _,dvd_refl _,dvd_refl _⟩,rfl,rfl,rfl⟩

include s₀ p lγ t q₁ q₂ grid hc cells bB size g₀ g₁

theorem cover_periodic : RepeatingOutputs n m l (P.coverEntries w α A γ J B D G) :=
  P.self_tiling.deck_limit w q₁ q₂ grid hc g₀ s₀ p lγ cells t bB g₁ size

include s₁

theorem physical_limits {z : ℝ} (hz : 0 < z) (uz : z ≤ 1) :
    EntryLimit atTop (P.replicatedJets w α A γ J B D G) (P.coverEntries w α A γ J B D G) ∧
    BoundedEntries (P.coverEntries w α A γ J B D G)
      (tensorRate (rootJetRate w α A γ J B)) (rootJetBudget w α A γ J B) ∧
    Tendsto (P.replicatedScalar w α A γ J B D G z) atTop (𝓝 (P.coverScalar w α A γ J B D G z)) := by
  have fit := size.mono (Nat.zero_le _)
  have u := replica_values (P := P) w q₁ q₂ grid hc g₀ g₁ s₀ p lγ cells t bB size fit
  have r := order_range (P := P) w 1 q₁ q₂ grid hc s₀ p lγ cells t bB (trivial n m l) size
    (curvatureLimit_pos bB w α A γ J).le
  have a := replicationRate_pos (P.physical_bounds w s₀ p lγ t q₁ q₂ grid hc cells bB size).rate r.1
  have q := P.physical_comparisons w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size (le_refl 0) fit u r.1 hz uz
  exact ⟨q.entries a,q.bounded a,q.scalar a⟩

end KSVacuum.Haar.Forest.Rect.Mesh
