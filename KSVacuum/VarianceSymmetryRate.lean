import KSVacuum.VarianceSymmetryAggregate

/-!
# Per-site estimates for finite-volume Taylor extraction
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
variable {ε : ℕ → ℝ} {Q : ℝ} (hz : 0 ≤ z)
  (a : ∀ j ≤ 4, ∀ x : Vert n m l,
    |P.parentOrder w α A γ J B D G V j x - P.parentTaylor w α A γ J B D G L j (root x) V| ≤ ε j)
  (q : ∀ x : Vert n m l, |P.quadraticGap w α A γ J B D G L D' (root x) V| ≤ Q)
variable {ρ C : ℝ} (u : P.RootedPerSite w α A γ J B ρ z D G V C)

/-- The two finite-domain estimates with a common scalar and the same tree tensors.
This assertion does not pass to an infinite-volume family of coefficients. -/
def FiniteParent (w : Window k) (α A γ J B ρ z : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) (L : ℕ) (D' : Responses g' f' c') (C : ℝ) : Prop :=
  let F := P.restrictedMass w (activity D G z) (chord (threshold ρ z)) V
  let Z := ∫ x in P.integrationBox w α A γ J B, P.scalarIntegrand D G z V w x
  let K := P.rescaledJets w α A γ J B D G L
  let predicted := P.extractedScalar w α A γ J B D G z - Series.action D' K (k*z) V
  let error := C * Fintype.card (Vert N M T) * z^4
  ClassicalSymmetry K ∧ LowerSymmetry K ∧ (∀ j ≤ 4, K j 1 = 0) ∧
    F ≠ ⊤ ∧ 0 < F.toReal ∧ 0 < Z ∧ |log F.toReal - predicted| ≤ error ∧
      |log Z - predicted| ≤ error

attribute [local irreducible] totalCost supplementCost forceLimit tolerance
include s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size
include hz a q u

theorem finite_parent_rate {K : ℝ} (hK : 0 ≤ K) (rate : cellLoss k z Q ε ≤ K * z^4) :
    P.FiniteParent w α A γ J B ρ z D G V L D' (C + K) := by
  obtain ⟨h,i,j,e,f⟩ := P.finite_parent_step V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size L D' z hz a q u
  obtain ⟨a₁,a₂⟩ := P.rescaledJets_symmetry w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size L
  have card : (Fintype.card (Vert n m l):ℝ) ≤ Fintype.card (Vert N M T) := by
    exact_mod_cast P.volume_le
  have r : C * Fintype.card (Vert N M T) * z^4 +
      Fintype.card (Vert n m l) * cellLoss k z Q ε ≤ (C+K) * Fintype.card (Vert N M T) * z^4 := by
    rw [add_mul,add_mul,mul_comm K,mul_assoc (Fintype.card (Vert N M T):ℝ)]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left rate (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right card (mul_nonneg hK (pow_nonneg hz _))))
  exact ⟨a₁,a₂,P.rescaledJets_linear w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size L,h,i,j,e.trans r,f.trans r⟩

end KSVacuum.Haar.Forest.Rect.Mesh
