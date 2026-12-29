import KSVacuum.RootedJetSaddle

/-!
# The first nonzero jet of a child vertex uses only the linear stationary graph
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
open Linearized
variable {q : ℕ}

def vertex (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (σ : ℝ) (x : Vert N M T) (F : Coefficient r) :=
  P.jointRoot w F 1 x ∘ P.identityGraph w α A γ J B D G σ

def principal (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (x : Vert N M T) (F : Coefficient r) :=
  iteratedFDeriv ℝ r (P.vertex w α A γ J B D 0 0 x F) 0

theorem graph_initial (w : Window k) (α A γ J B : ℝ) (D : Responses g f c) (G G' : Entries) :
    P.identityGraph w α A γ J B D G 0 = P.identityGraph w α A γ J B D G' 0 := by
  have h : P.identityEnergy w D G 0 = P.identityEnergy w D G' 0 := by
    funext X y
    simp [identityEnergy,classical,fiberEnergy,classicalEnergy]
  rw [identityGraph,identityGraph,h]

include s₀ p lγ cells bB size t q₁ q₂ grid hc hσ hF hp

theorem vertex_flat : FlatJet 0 r (P.vertex w α A γ J B D G σ x F) := by
  refine FlatJet.precompose ?_
    (P.identity_graph_smooth w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size)
  rw [P.identity_graph_zero w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size]
  exact P.jointRoot_flat x w hF hp

theorem vertex_substitution {U : (Edge n m l → Color) → P.Joint}
    (a : MatchJet 0 q (P.identityGraph w α A γ J B D G σ) U)
    (b : o + 1 ≤ q+r) :
    iteratedFDeriv ℝ o (P.vertex w α A γ J B D G σ x F) 0 =
      iteratedFDeriv ℝ o (P.jointRoot w F 1 x ∘ U) 0 := by
  have e := P.identity_graph_zero w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size
  have m : FlatJet (P.identityGraph w α A γ J B D G σ 0) r (P.jointRoot w F 1 x) := by
    rw [e]
    exact P.jointRoot_flat x w hF hp
  exact (a.post_flat (m := r-1) m.smooth
    (fun i il hi => m.zero _ (by omega))).eq o (by omega)

theorem vertex_principal :
    iteratedFDeriv ℝ r (P.vertex w α A γ J B D G σ x F) 0 =
      P.principal w α A γ J B D x F := by
  have a := P.linear_graph_match w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size
  rw [P.graph_initial w α A γ J B D G 0] at a
  exact P.vertex_substitution x w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size hF hp a (by omega)

theorem vertex_vanish (e : o < r) :
    iteratedFDeriv ℝ o (P.vertex w α A γ J B D G σ x F) 0 = 0 :=
  (P.vertex_flat x w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size hF hp).zero _ e

include s₁ t₁ in
theorem vertex_lower (a : Earlier 0 o G G') (lo : 2 ≤ o) (hr : 3 ≤ r) :
    iteratedFDeriv ℝ o (P.vertex w α A γ J B D G σ x F) 0 =
      iteratedFDeriv ℝ o (P.vertex w α A γ J B D G' σ x F) 0 :=
  P.vertex_substitution x w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size hF hp
    (P.lower_graph_match w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size s₁ t₁ o a lo) (by omega)

end KSVacuum.Haar.Forest.Rect.Mesh
