import KSVacuum.RootedJetCirculation
import KSVacuum.RootedJetReading
import KSVacuum.RootedJetPermutation
import KSVacuum.RootedJetMatrix
import KSVacuum.VarianceSymmetryLimit

/-!
# The normalized tensor substitution on the actual child cells and nontree links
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
open Uneven.Slab.Elliptic.Exhaustion hiding origin
variable (L₀ : ℕ)
variable (pA : 0 ≤ A) (b₁ : Series.Slot) (Z₁ : Fin r → Edge n m l → Color)

variable (eF : ∀ v I (σ : Equiv.Perm (Fin r)), F v (I ∘ σ) = F v I)

def boxDirection (n m l L : ℕ) (v : Energy.Lattice) (q : Series.Slot) :=
  insertColour (treePick n m l L v q.1) (axis q.2)

def boxRow (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (L : ℕ) (v : Energy.Lattice) (x : Vert N M T) (i q : Series.Slot) :=
  P.liftedReading w α A γ J B D x i (boxDirection n m l L v q)

def boxAction (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (L j : ℕ) (F : Coefficient r) : Coefficient r :=
  fun v q => ((k:ℝ)/(k:ℝ)^j) *
    ∑ x ∈ univ.filter (fun x => P.parentCell x = project n m l v),
      slotAction (P.boxRow w α A γ J B D L v x) (F (root x)) q

include hF hp in
theorem box_summable (α A γ J B : ℝ) (D : Responses g f c)
    (v : Energy.Lattice) (q : Slots r) :
    Summable (fun I => F (root x) I * Local.kernel (P.boxRow w α A γ J B D L₀ v x) I q) :=
  reading_summable (root x) hF hp
    (fun i => P.linearLift w α A γ J B D 0 0 (boxDirection n m l L₀ v (q i)))

include p lγ cells bB size q₁ q₂ grid hc pA hF hp eF

theorem normalized_principal :
    P.principal w α A γ J B D x F Z₁ / (r.factorial:ℝ) =
      ∑' I, F (root x) I * ∏ i, P.liftedReading w α A γ J B D x (I i) (Z₁ i) :=
  normalize_slots (root x) (K := fun i b => P.liftedReading w α A γ J B D x b (Z₁ i))
    (eF (root x))
    (reading_summable (root x) hF hp (fun i => P.linearLift w α A γ J B D 0 0 (Z₁ i))).hasSum
    (P.principal_sum x w p lγ q₁ q₂ grid hc cells bB size hF hp pA Z₁)

theorem diagonal_formula (j : ℕ) :
    P.diagonalTensor w α A γ J B D L₀ j F = P.boxAction w α A γ J B D L₀ j F := by
  funext v q
  rw [diagonalTensor,principalCell,_root_.sum_apply,Finset.sum_div,boxAction]
  congr 1
  exact sum_congr rfl fun x _ =>
    P.normalized_principal x w p lγ q₁ q₂ grid hc cells bB size hF hp pA
      (fun i => boxDirection n m l L₀ v (q i)) eF

end KSVacuum.Haar.Forest.Rect.Mesh
