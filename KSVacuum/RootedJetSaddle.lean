import KSVacuum.RootedJetJoint
import KSVacuum.RectHomotopyIntegral

/-!
# The degree r stationary graph only requires energy through degree r plus one
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open StarBlock Atlas.ArrayChart
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (s : P.Star) (a : P.Slot) (e : P.Residual) (j : Fin 6)
  (w : Window k) (y : P.Residual → Color)
open TreeChart TreeChart.Series Hessian.Coordinates Metric
open Uneven.Slab.Elliptic.Exhaustion.Energy.Flow
variable {d : ℕ} {g f : Uneven.AxisMap d} {c α γ J K σ A : ℝ}
  {D : Responses g f c} {G : Entries} (s₀ : Series.Admissible G α A) (p : 0 < α)
  (a₀ : Assignment D γ J K) (lγ : 0 < γ) (t : ClassicalSymmetry G) (b : Curvature V w.parent)
  (u : P.Scalar → ℝ)
variable (hσ : |σ| ≤ 1) {L R ε : ℝ}
  (T₀ : P.Scalar → Vert n m l → GroupQ) (e₀ : 0 ≤ ε)
variable {B β z E : ℝ} {X Y : ℕ} (q₁ : g.Repeats N X) (q₂ : f.Repeats M Y)
  (grid : CompleteGrid g f c B β) (hc : 0 < c)
  (cells : Assignment D γ J (8192*B)) (bB : 0 < B)
variable {δ : ℝ} (b₀ : Curvature V δ) (i : P.Scalar)
variable (size : FitsWindow n m l (depthAt w α A γ J B))
  (small : δ ≤ curvatureLimit w α A γ J B)

attribute [local irreducible] totalCost supplementCost forceLimit tolerance
open Real
open Jets
variable {ε C C₀ D₀ : ℝ}

attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth
variable (Z : Edge n m l → Color) (h : ℝ)
variable {X₀ : Edge n m l → Color}
  (sδ : δ ≤ curvatureLimit w α A γ J B/2)
  (hX : ‖X₀‖ ≤ chartRadius w α A γ J B)
  (hs : σ ∈ Set.Ioo (0:ℝ) 1)
open Perturbed.Variance.Roots
variable {τ H₀ : ℝ} {F : Coefficient r} (hF : Controlled F τ H₀) (hp : 0 < τ)
variable {G' : Entries} {s' : ℝ} {o j₀ : ℕ}
  (s₁ : Series.Admissible G' α A) (t₁ : ClassicalSymmetry G') (hs' : |s'| ≤ 1)

def identityGraph (w : Window k) (α A γ J B : ℝ) (D : Responses g f c) (G : Entries) (s : ℝ) :=
  Coordinates.graph (freeRadius w α A γ J B) (P.identityEnergy w D G s)

include s₀ p lγ cells bB size t q₁ q₂ grid hc hσ

theorem identity_well :
    ∀ᶠ X in 𝓝 0, Well P.scalarGrid (2*min α γ) (Linearized.gapConstant k B)
      (rowCost w α A γ J) (multiplicity k*8) (freeRadius w α A γ J B)
      (variationBound w α A γ J) 3 (P.identityEnergy w D G σ X) := by
  filter_upwards [shifted_eventually 1 (trivial n m l)
    (curvatureLimit_pos bB w α A γ J)] with X a
  exact P.classical_well _ w s₀ p lγ t hσ q₁ q₂ grid hc cells bB a size le_rfl

theorem identity_point :
    Coordinates.point (freeRadius w α A γ J B) (P.identityEnergy w D G σ 0) = 0 := by
  rw [identityEnergy,shifted_zero]
  exact P.saddle_zero w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size

theorem identity_graph_zero :
    P.identityGraph w α A γ J B D G σ 0 = 0 :=
  Prod.ext rfl (P.identity_point w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size)

theorem identity_graph_smooth :
    ContDiffAt ℝ ∞ (P.identityGraph w α A γ J B D G σ) 0 :=
  (P.graph_cost 1 w s₀ p lγ t hσ q₁ q₂ grid hc cells bB (trivial n m l) size
    (half_pos (curvatureLimit_pos bB w α A γ J)).le
    (by rw [norm_zero]; exact (chartRadius_pos bB w α A γ J).le)).smooth

include s₁ t₁ hs' in
theorem identity_graph_match (o : ℕ)
    (e : ∀ i ∈ Icc 3 10, i ≤ o+1 → σ = s' ∧ G 0 i = G' 0 i) :
    MatchJet 0 o (P.identityGraph w α A γ J B D G σ)
      (P.identityGraph w α A γ J B D G' s') :=
  MatchJet.stationary (free_pos bB w α A γ J) (free_pos bB w α A γ J)
    (P.identity_well w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size)
    (P.identity_well w s₁ p lγ t₁ hs' q₁ q₂ grid hc cells bB size)
    (P.identity_point w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size)
    (P.identity_point w s₁ p lγ t₁ hs' q₁ q₂ grid hc cells bB size)
    (P.energy_match w s₀ p lγ cells s₁ (o+1) e)

include s₁ t₁ in
theorem lower_graph_match (r : ℕ) (a : Earlier 0 r G G') (l : 2 ≤ r) :
    MatchJet 0 (r-2) (P.identityGraph w α A γ J B D G σ)
      (P.identityGraph w α A γ J B D G' σ) := by
  apply P.identity_graph_match w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size s₁ t₁ hσ
  intro i hi e
  have m := mem_Icc.mp hi
  exact ⟨rfl,a.degree (by unfold Local.Listed; omega) (by simp; omega) (by omega)⟩

theorem linear_graph_match :
    MatchJet 0 1 (P.identityGraph w α A γ J B D G σ) (P.identityGraph w α A γ J B D G 0) := by
  apply P.identity_graph_match w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size s₀ t (by norm_num)
  intro j hj h
  have := mem_Icc.mp hj
  omega

end KSVacuum.Haar.Forest.Rect.Mesh
