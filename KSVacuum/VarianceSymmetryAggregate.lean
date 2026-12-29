import KSVacuum.VarianceSymmetryAction
import KSVacuum.VarianceSymmetryLoss
import KSVacuum.VarianceRootUniform

/-!
# The logarithm after the finite parent Taylor step, with a separate error for each order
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
attribute [local irreducible] totalCost supplementCost forceLimit tolerance
include s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size
include hz a q

theorem parent_action_loss :
    |(∑ x, P.parentExpansion w α A γ J B D G V z x) -
      (-P.extractedScalar w α A γ J B D G z +
        Series.action D' (P.rescaledJets w α A γ J B D G L) (k*z) V)| ≤
      Fintype.card (Vert n m l) * cellLoss k z Q ε := by
  have u := P.parentTaylor_bound V w L z hz a
  have b := P.quadraticGap_bound V w L D' z hz q
  refine (abs_sub_le _ (∑ x : Vert n m l, P.parentTaylorValue w α A γ J B D G L z (root x) V)
    _).trans ?_
  rw [cellLoss,mul_add]
  apply add_le_add
  · rw [← sum_sub_distrib]
    exact absolute_card u
  rw [P.parentTaylor_action V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size L D' z,add_sub_cancel_left]
  exact b

theorem positive_log_loss {Z R : ℝ}
    (h : |-log Z - ∑ x, P.parentExpansion w α A γ J B D G V z x| ≤ R) :
    |log Z - (P.extractedScalar w α A γ J B D G z -
      Series.action D' (P.rescaledJets w α A γ J B D G L) (k*z) V)| ≤
      R + Fintype.card (Vert n m l) * cellLoss k z Q ε := by
  have b := P.parent_action_loss V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size L D' z hz a q
  rw [← abs_neg,show -(log Z - (P.extractedScalar w α A γ J B D G z -
      Series.action D' (P.rescaledJets w α A γ J B D G L) (k*z) V)) =
    -log Z - (-P.extractedScalar w α A γ J B D G z +
      Series.action D' (P.rescaledJets w α A γ J B D G L) (k*z) V) by ring]
  exact (abs_sub_le _ _ _).trans (add_le_add h b)

theorem finite_parent_step {ρ C : ℝ} (u : P.RootedPerSite w α A γ J B ρ z D G V C) :
    let F := P.restrictedMass w (activity D G z) (chord (threshold ρ z)) V
    let Z := ∫ x in P.integrationBox w α A γ J B, P.scalarIntegrand D G z V w x
    let predicted := P.extractedScalar w α A γ J B D G z -
      Series.action D' (P.rescaledJets w α A γ J B D G L) (k*z) V
    let error := C * Fintype.card (Vert N M T) * z^4 +
      Fintype.card (Vert n m l) * cellLoss k z Q ε
    F ≠ ⊤ ∧ 0 < F.toReal ∧ 0 < Z ∧ |log F.toReal - predicted| ≤ error ∧
      |log Z - predicted| ≤ error := by
  obtain ⟨_,b,c,d,e,f,_⟩ := u
  exact ⟨b,c,d,P.positive_log_loss V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size L D' z hz a q e,
    P.positive_log_loss V w s₀ p lγ t s₁ q₁ q₂ grid hc cells bB size L D' z hz a q f⟩

end KSVacuum.Haar.Forest.Rect.Mesh
