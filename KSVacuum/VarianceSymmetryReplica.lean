import KSVacuum.VarianceSymmetryActualBounds
import KSVacuum.VarianceSymmetryReplicate
import KSVacuum.VarianceSymmetryStationary
import KSVacuum.VarianceRootRepeatedScalar

/-!
# A nested sequence of genuine replicated meshes exhausting every fixed box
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

abbrev replicaFactor (i : ℕ) := 2^i * 4
abbrev replica (P : Mesh k N M T n m l) (i : ℕ) := P.replicated (replicaFactor i)

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem replica_tiling (i : ℕ) : MeshTiling P (P.replica i) :=
  P.replicated_tiling _

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem replica_nested {i j : ℕ} (a : i ≤ j) : MeshTiling (P.replica i) (P.replica j) :=
  P.replicated_nested (mul_dvd_mul (pow_dvd_pow 2 a) (dvd_refl 4))

theorem replica_fits (i : ℕ) :
    FitsWindow (n*replicaFactor i) (m*replicaFactor i) (l*replicaFactor i) i := by
  have p (n : ℕ) [NeZero n] : 2*(i+1) < n * replicaFactor i := by
    have t := Nat.mul_le_mul_right (replicaFactor i) (show 1 ≤ n from NeZero.pos n)
    rw [one_mul] at t
    have u := Nat.lt_two_pow_self (n := i)
    unfold replicaFactor at *
    omega
  exact ⟨p _,p _,p _⟩

def replicatedJets (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (i : ℕ) :=
  (P.replica i).rescaledJets w α A γ J B D G i

def replicatedScalar (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (z : ℝ) (i : ℕ) :=
  P.repeatedScalar (P.replica i) w α A γ J B D G z

include s₀ p lγ t q₁ q₂ grid hc cells bB size

theorem replica_bounds (i : ℕ) :
    (P.replica i).ParentBounds w α A γ J B D G (chartRadius w α A γ J B/2) (curvatureLimit w α A γ J B/2)
      (rootJetRate w α A γ J B) (rootJetExterior w α A γ J B) (rootJetPrice w α A γ J B) :=
  (P.replica i).physical_bounds w s₀ p lγ t (repeat_period q₁ _) (repeat_period q₂ _)
    grid hc cells bB ((P.replica_tiling i).parent.fits size)

include s₁ in
theorem replica_bounded (i : ℕ) :
    BoundedEntries (P.replicatedJets w α A γ J B D G i) (tensorRate (rootJetRate w α A γ J B))
      (rootJetBudget w α A γ J B) :=
  (P.replica i).physical_rescaled w s₀ p lγ t s₁ (repeat_period q₁ _) (repeat_period q₂ _)
    grid hc cells bB ((P.replica_tiling i).parent.fits size) (replica_fits i)

end KSVacuum.Haar.Forest.Rect.Mesh
