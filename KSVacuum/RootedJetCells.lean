import KSVacuum.RootedJetAverage
import KSVacuum.VarianceRootJetDifference
import KSVacuum.VarianceSymmetryProfiles

/-!
# A common diagonal rule for the homotopy and the four rows from the heat recursion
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
open MinimumPath
attribute [local irreducible] graphPrice pathPrice jointPrice higherPrice childPrice parentPrice

def rowSource (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (j : ℕ) (x : Vert N M T) :=
  if j = 0 then P.cellProfile w α A γ J B D G x
  else P.rowRoot w α A γ J B D G 1 j x

def parentSource (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (j : ℕ) (v : Vert n m l) :=
  ∑ x ∈ univ.filter (fun x => P.parentCell x = v), P.rowSource w α A γ J B D G j x

def principalCell (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (v : Vert n m l) (F : Coefficient r) :=
  ∑ x ∈ univ.filter (fun x => P.parentCell x = v), P.principal w α A γ J B D x F

theorem source_zero (α A γ J B : ℝ) (D : Responses g f c) (G : Entries) :
    P.parentSource w α A γ J B D G 0 v = P.orderChart w α A γ J B D G 0 (root v) := by
  funext Y
  simp only [parentSource,Finset.sum_apply,rowSource,ite_true,orderChart,
    root_projects,parentOrder,parentValue,gather,cellProfile]

theorem source_succ (o : ℕ) (α A γ J B : ℝ) (D : Responses g f c) (G : Entries) :
    P.parentSource w α A γ J B D G (o+1) v = P.directProfile w α A γ J B D G G 1 o v := by
  funext Y
  simp only [parentSource,Finset.sum_apply,rowSource,Nat.succ_ne_zero,ite_false,
    directProfile,directCell,gather,rowRoot,rowDegrees]
  rfl

theorem direct_congr (a : RowsThrough o G G') (α A γ J B : ℝ) (D : Responses g f c) :
    P.directProfile w α A γ J B D G G' 1 o v = P.directProfile w α A γ J B D G' G' 1 o v := by
  funext Y
  unfold directProfile directCell directRow saddle
  rw [P.rows_classical _ w a 1 D]

include s₀ p lγ cells bB size t q₁ q₂ grid hc

theorem rowSource_smooth (j : ℕ) : ContDiffAt ℝ ∞ (P.rowSource w α A γ J B D G j x) 0 := by
  rw [rowSource]
  split
  · exact (P.child_cost x 1 w s₀ p lγ t q₁ q₂ grid hc cells bB (trivial n m l) size
      (half_pos (curvatureLimit_pos bB w α A γ J)).le
      (X₀ := 0) (by rw [norm_zero]; exact chartRadius_pos bB w α A γ J)).smooth
  apply ContDiffAt.sum (s := rowDegrees j)
    (f := fun i => P.vertex w α A γ J B D G 1 x (G j i))
  intro i hi
  have u := row_mem.mp hi
  exact (P.vertex_flat x w s₀ p lγ t (by simp) q₁ q₂ grid hc cells bB size
    (s₀ j i u.1 u.2) p).smooth

theorem parentSource_jet (j r : ℕ) :
    iteratedFDeriv ℝ r (P.parentSource w α A γ J B D G j v) 0 =
      ∑ x ∈ univ.filter (fun x => P.parentCell x = v),
        iteratedFDeriv ℝ r (P.rowSource w α A γ J B D G j x) 0 :=
  iteratedFDeriv_sum_apply (f := P.rowSource w α A γ J B D G j)
    fun x _ => (P.rowSource_smooth x w s₀ p lγ t q₁ q₂ grid hc cells bB size j).of_le (by simp)

include s₁ t₁ a

theorem source_diagonal (l : r ∈ rowDegrees j₀) :
    iteratedFDeriv ℝ r (P.rowSource w α A γ J B D G j₀ x) 0 -
      iteratedFDeriv ℝ r (P.rowSource w α A γ J B D G' j₀ x) 0 =
    P.principal w α A γ J B D x (G j₀ r) - P.principal w α A γ J B D x (G' j₀ r) := by
  rw [rowSource,rowSource]
  split
  · subst j₀
    exact P.cell_diagonal x w s₀ p lγ t q₁ q₂ grid hc cells bB size s₁ t₁ a l
  exact P.row_diagonal x w s₀ p lγ t (by simp) q₁ q₂ grid hc cells bB size s₁ t₁ a l

theorem parentSource_diagonal (l : r ∈ rowDegrees j₀) :
    iteratedFDeriv ℝ r (P.parentSource w α A γ J B D G j₀ v) 0 -
      iteratedFDeriv ℝ r (P.parentSource w α A γ J B D G' j₀ v) 0 =
    P.principalCell w α A γ J B D v (G j₀ r) - P.principalCell w α A γ J B D v (G' j₀ r) := by
  rw [P.parentSource_jet v w s₀ p lγ t q₁ q₂ grid hc cells bB size,
    P.parentSource_jet v w s₁ p lγ t₁ q₁ q₂ grid hc cells bB size,
    principalCell,principalCell,← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => P.source_diagonal x w s₀ p lγ t q₁ q₂ grid hc cells bB
    size s₁ t₁ a l

end KSVacuum.Haar.Forest.Rect.Mesh
