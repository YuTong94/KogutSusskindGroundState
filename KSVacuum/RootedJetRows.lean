import KSVacuum.RootedJetLeading

/-!
# Only the matching degree can change the extracted jet of a row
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
variable (a : Earlier j₀ r G G')

def rowDegrees (j : ℕ) := Icc (if j = 0 then 3 else 2) (10-2*j)

theorem row_mem {j i : ℕ} : i ∈ rowDegrees j ↔ Local.Listed j i ∧ (j,i) ≠ (0,2) := by
  simp only [rowDegrees,mem_Icc,Local.Listed,ne_eq,Prod.mk.injEq]
  split <;> omega

def rowRoot (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (σ : ℝ) (j : ℕ) (x : Vert N M T) (X : Edge n m l → Color) :=
  ∑ i ∈ rowDegrees j, P.vertex w α A γ J B D G σ x (G j i) X

theorem previous_graph (a : RowsThrough o G G') (α A γ J B : ℝ) (D : Responses g f c) (s : ℝ) :
    P.identityGraph w α A γ J B D G s = P.identityGraph w α A γ J B D G' s := by
  have h : P.identityEnergy w D G s = P.identityEnergy w D G' s :=
    funext fun X => P.rows_classical (shiftedParent 1 X) w a s D
  rw [identityGraph,identityGraph,h]

include s₀ p lγ cells bB size t q₁ q₂ grid hc hσ

theorem row_jet_sum (j r : ℕ) :
    iteratedFDeriv ℝ r (P.rowRoot w α A γ J B D G σ j x) 0 =
      ∑ i ∈ rowDegrees j, iteratedFDeriv ℝ r (P.vertex w α A γ J B D G σ x (G j i)) 0 := by
  refine iteratedFDeriv_fun_sum_apply
    (f := fun i => P.vertex w α A γ J B D G σ x (G j i)) ?_
  intro i hi
  have u := row_mem.mp hi
  exact (P.vertex_flat x w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size
    (s₀ j i u.1 u.2) p).smooth.of_le (by simp)

include s₁ t₁ a

theorem row_other {i : ℕ} (hi : i ∈ rowDegrees j₀) (e : i ≠ r) :
    iteratedFDeriv ℝ r (P.vertex w α A γ J B D G σ x (G j₀ i)) 0 =
      iteratedFDeriv ℝ r (P.vertex w α A γ J B D G' σ x (G' j₀ i)) 0 := by
  have u := row_mem.mp hi
  have l := s₀ j₀ i u.1 u.2
  have m := s₁ j₀ i u.1 u.2
  rcases lt_or_gt_of_ne e with b | b
  · rw [← a.degree u.1 u.2 b]
    cases j₀ with
    | zero =>
      have v := u.1.1
      have y : i ≠ 2 := by simpa using u.2
      exact P.vertex_lower x w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size l p s₁ t₁ a
        (by omega) (by omega)
    | succ j =>
      rw [vertex,vertex,P.previous_graph w a.rows α A γ J B D σ]
  rw [P.vertex_vanish x w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size l p b,
    P.vertex_vanish x w s₁ p lγ t₁ hσ q₁ q₂ grid hc cells bB size m p b]

theorem row_diagonal (hr : r ∈ rowDegrees j₀) :
    iteratedFDeriv ℝ r (P.rowRoot w α A γ J B D G σ j₀ x) 0 -
      iteratedFDeriv ℝ r (P.rowRoot w α A γ J B D G' σ j₀ x) 0 =
    P.principal w α A γ J B D x (G j₀ r) - P.principal w α A γ J B D x (G' j₀ r) := by
  have u := row_mem.mp hr
  rw [P.row_jet_sum x w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size,
    P.row_jet_sum x w s₁ p lγ t₁ hσ q₁ q₂ grid hc cells bB size,← sum_sub_distrib,
    sum_eq_single_of_mem r hr]
  · rw [P.vertex_principal x w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size (s₀ _ _ u.1 u.2) p,
      P.vertex_principal x w s₁ p lγ t₁ hσ q₁ q₂ grid hc cells bB size (s₁ _ _ u.1 u.2) p]
  intro i hi e
  exact sub_eq_zero.mpr (P.row_other x w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size s₁ t₁ a hi e)

end KSVacuum.Haar.Forest.Rect.Mesh
