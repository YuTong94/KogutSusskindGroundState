import KSVacuum.RootedJetRecursion
import KSVacuum.RootedJetMixed
import KSVacuum.RectHomotopyQuadratic

/-!
# Identification of every derivative leg with the circulation of the linear minimizing lift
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

theorem absent_admissible (α : ℝ) (pA : 0 ≤ A) :
    Series.Admissible 0 α A := fun _ d _ _ => controlled_zero d α pA

theorem absent_symmetric : ClassicalSymmetry 0 := by
  intro d _ v e X g
  simp [colourSum]

def liftedReading (w : Window k) (α A γ J B : ℝ) (D : Responses g f c)
    (x : Vert N M T) (b : Series.Slot) (Z : Edge n m l → Color) :=
  (reading (root x) (P.linearLift w α A γ J B D 0 0 Z) b.2 b.1).re

include p lγ cells bB size q₁ q₂ grid hc pA

theorem base_graph_smooth : ContDiffAt ℝ ∞ (P.identityGraph w α A γ J B D 0 0) 0 :=
  P.identity_graph_smooth w (absent_admissible α pA) p lγ absent_symmetric
    (by norm_num) q₁ q₂ grid hc cells bB size

theorem base_graph_zero : P.identityGraph w α A γ J B D 0 0 0 = 0 :=
  P.identity_graph_zero w (absent_admissible α pA) p lγ absent_symmetric
    (by norm_num) q₁ q₂ grid hc cells bB size

theorem base_graph_family (i : Edge N M T) :
    FamilyAt (P.identityGraph w α A γ J B D 0 0 0) (fun t => P.jointLinks w t i) := by
  rw [P.base_graph_zero w p lγ q₁ q₂ grid hc cells bB size pA]
  exact P.jointLinks_family w i

theorem leg_rate :
    slotRate (P.jointLinks w) (P.identityGraph w α A γ J B D 0 0) (root x) b₁ Z =
      P.liftedReading w α A γ J B D x b₁ Z := by
  have z := P.base_graph_zero w p lγ q₁ q₂ grid hc cells bB size pA
  have b := flat_component (root x)
    (P.base_graph_family w p lγ q₁ q₂ grid hc cells bB size pA)
    (P.base_graph_smooth w p lγ q₁ q₂ grid hc cells bB size pA) b₁
    (by rw [z,P.jointLinks_one])
  have d := (b.smooth.differentiableAt (by simp)).hasFDerivAt
  have u : HasDerivAt (fun t : ℝ => t • Z) Z 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const Z
  have a := d.comp_hasDerivAt_of_eq 0 u (zero_smul ℝ Z).symm
  have tangent := P.stationary_tangent w (absent_admissible α pA) p lγ absent_symmetric
    (σ := 0) (by norm_num) q₁ q₂ grid hc cells bB size (exponential_tangent Z)
  rw [colourField_imaginary] at tangent
  change HasDerivAt (fun s : ℝ => Series.component (root x)
    (P.saddleField w α A γ J B D 0 0 (shiftedParent 1 (s • Z))) b₁) _ 0 at a
  have i (s : ℝ) : shiftedParent (1 : Edge n m l → GroupQ) (s • Z) = exponential Z s := by
    funext e
    simp [shiftedParent,exponential]
  simp only [i] at a
  exact a.unique (chi_deriv _ _ _ tangent b₁.2)

include hF hp in
theorem principal_sum :
    HasSum (fun I => F (root x) I * ∑ σ : Equiv.Perm (Fin r),
      ∏ i, P.liftedReading w α A γ J B D x (I i) (Z₁ (σ i)))
      (P.principal w α A γ J B D x F Z₁) := by
  have z := P.base_graph_zero w p lγ q₁ q₂ grid hc cells bB size pA
  have a := leading_family (root x) hF hp
    (P.base_graph_family w p lγ q₁ q₂ grid hc cells bB size pA)
    (P.base_graph_smooth w p lγ q₁ q₂ grid hc cells bB size pA)
    (by rw [z,P.jointLinks_one]) Z₁
  simp only [P.leg_rate x w p lγ q₁ q₂ grid hc cells bB size (pA := pA)] at a
  exact a

end KSVacuum.Haar.Forest.Rect.Mesh
