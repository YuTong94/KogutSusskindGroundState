import KSVacuum.VarianceSymmetryReplica
import KSVacuum.VarianceSymmetryBaseScalar
import KSVacuum.VarianceSymmetryPeriods

/-!
# Derivation of simultaneous tensor and scalar comparisons for actual replicated meshes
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

variable {S L : ℕ} {ν U z : ℝ}

structure ReplicaValues (w : Window k) (α A γ J B : ℝ) (D : Responses g f c) (G : Entries)
    (S : ℕ) (ν U : ℝ) : Prop where
  base : ∀ᶠ i in atTop, (P.replica_tiling i).ValuesClose w α A γ J B D G
    (curvatureLimit w α A γ J B/2) S ν U
  nested : ∀ᶠ i in atTop, ∀ᶠ j in atTop, ∀ a : i ≤ j, (P.replica_nested a).ValuesClose
    w α A γ J B D G (curvatureLimit w α A γ J B/2) i ν U

def replicaPrice (w : Window k) (α A γ J B U : ℝ) :=
  replicationPrice k (chartRadius w α A γ J B/2) (curvatureLimit w α A γ J B/2)
    (rootJetExterior w α A γ J B) U (rootJetPrice w α A γ J B)

include s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size

theorem physical_comparisons (a : S ≤ L) (fit : FitsWindow n m l S)
    (e : P.ReplicaValues w α A γ J B D G S ν U) (u : 0 < ν) (hz : 0 < z) (uz : z ≤ 1) :
    PeriodComparisons atTop id (P.replicatedJets w α A γ J B D G)
      (P.replicatedScalar w α A γ J B D G z) (P.rescaledJets w α A γ J B D G L)
      (P.extractedScalar w α A γ J B D G z) S
      (tensorRate (rootJetRate w α A γ J B)) (rootJetBudget w α A γ J B)
      (replicationRate (rootJetRate w α A γ J B) ν) (replicaPrice w α A γ J B U)
      (4*|U| * Fintype.card (Vert n m l) / z) := by
  have c := P.physical_bounds w s₀ p lγ t q₁ q₂ grid hc cells bB size
  have r := P.replica_bounds w s₀ p lγ t q₁ q₂ grid hc cells bB size
  refine ⟨tendsto_id,Eventually.of_forall (P.replica_bounded w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size),?_,?_,?_,?_⟩
  · filter_upwards [e.nested] with i h
    filter_upwards [h,eventually_ge_atTop i] with j t b
    exact (P.replica_nested b).entries_close w (r i) (r j) (t b) u (replica_fits i) le_rfl b
  · filter_upwards [e.nested] with i h
    filter_upwards [h,eventually_ge_atTop i] with j t b
    exact (P.replica_nested b).scalar_close w P (t b) c.rate u c.curvature hz uz
  · filter_upwards [e.base,eventually_ge_atTop S] with i h b
    exact (P.replica_tiling i).entries_close w c (r i) h u fit a b
  filter_upwards [e.base] with i h
  rw [← P.repeatedScalar_self w s₀ p lγ t q₁ q₂ grid hc cells bB size z]
  exact (P.replica_tiling i).scalar_close w P h c.rate u c.curvature hz uz

end KSVacuum.Haar.Forest.Rect.Mesh
