import KSVacuum.VarianceRootJetRecursion
import KSVacuum.VarianceRootTransfer

/-!
# Exact input jet budget for the physical Taylor extraction at a parent cell
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (x : Vert N M T) (v : Vert n m l)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
open Hessian Cube.Matrix Finset
open StarBlock Atlas.ArrayChart
variable (H : Vert n m l → GroupQ) (V : Edge n m l → GroupQ) (U : Edge N M T → GroupQ)
  (s : P.Star) (e : P.Residual) (j : Fin 6)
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
open Perturbed.Variance
open Perturbed.Variance.Roots
variable {F : Entries} {o : ℕ}

def inputFamily (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) (X : Edge n m l → Color) :=
  P.bulkInputs w α A γ J B D G (shiftedParent V X)

def rootFamily (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G : Entries) (V : Edge n m l → GroupQ) (b : P.BulkRoot) (X : Edge n m l → Color) :=
  P.bulkRootInputs w α A γ J B D G (shiftedParent V X) b

structure ProfileMatch (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (G F : Entries) (V : Edge n m l → GroupQ) (r o : ℕ) : Prop where
  inputs : Prescribed 0 0 r o (P.inputFamily w α A γ J B D G V) (P.inputFamily w α A γ J B D F V)
  roots : ∀ b, Prescribed 0 0 r o (P.rootFamily w α A γ J B D G V b)
    (P.rootFamily w α A γ J B D F V b)

namespace ProfileMatch
variable {P V w} (h : P.ProfileMatch w α A γ J B D G F V r o)
include h

theorem matched :
    MatchJet 0 r (P.parentProfile w α A γ J B D G V o v) (P.parentProfile w α A γ J B D F V o v) := by
  apply MatchJet.sum (S := P.rootsAt v)
    (F := fun b X => P.bulkRootCoefficient w α A γ J B D G (shiftedParent V X) b o)
    (G := fun b X => P.bulkRootCoefficient w α A γ J B D F (shiftedParent V X) b o)
  exact fun b _ => (part_jet h.inputs (h.roots b)).fix_free

theorem derivative :
    iteratedFDeriv ℝ r (P.parentProfile w α A γ J B D G V o v) 0 =
      iteratedFDeriv ℝ r (P.parentProfile w α A γ J B D F V o v) 0 :=
  (h.matched v).eq _ le_rfl

end ProfileMatch

theorem input_derivative_budget {j : ℕ} (a : j ≤ o) (b : r + 2*(o+1) ≤ 10) :
    r + 2*(o-j) ≤ 10-2*(j+1) ∧ r + 2*(o-j) + 2 ≤ 10 := by omega

end KSVacuum.Haar.Forest.Rect.Mesh
