import KSVacuum.VarianceRootLabelledTail
import KSVacuum.VarianceRootLabelledGradient
import KSVacuum.RectHomotopyRoots

/-!
# The actual classical action as a sum of anchored mixed jets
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
open Jets
attribute [local irreducible] freeRadius curvatureLimit zLimit cubeRadius chargeWidth

def mixedClassicalRoot (w : Window k) (D : Responses g f c) (G : Entries)
    (σ : ℝ) (x : Vert N M T) (y : P.MixedAxis → ℝ) :=
  P.mixedRoot w (tensor D) x y + σ * ∑ i ∈ Icc 3 10, P.mixedRoot w (G 0 i) x y

def mixedClassical (w : Window k) (D : Responses g f c) (G : Entries)
    (σ : ℝ) (y : P.MixedAxis → ℝ) :=
  P.classical w D G σ (shiftedParent 1 (P.mixParent y)) (P.mixFree y)

def flatClassicalPrice (w : Window k) (α A γ J : ℝ) (r : ℕ) :=
  flatRootPrice w 2 γ (3*exp γ*J) r + ∑ i ∈ Icc 3 10, flatRootPrice w i α A r

theorem flatClassicalPrice_nonneg (w : Window k) (α A γ J : ℝ) (r : ℕ) :
    0 ≤ flatClassicalPrice w α A γ J r :=
  add_nonneg (flatRoot_nonneg ..) (sum_nonneg fun _ _ => flatRoot_nonneg ..)

include lγ a₀

theorem mixedClassical_eq (σ : ℝ) :
    P.mixedClassical w D G σ = fun y => ∑ x, P.mixedClassicalRoot w D G σ x y := by
  funext y
  simp only [mixedClassicalRoot,sum_add_distrib,← mul_sum]
  change P.classical w D G σ (shiftedParent 1 (P.mixParent y)) (P.mixFree y) =
    term (tensor D) (P.fields w (shiftedParent 1 (P.mixParent y)) (P.bundle (P.mixFree y))) +
      σ * ∑ x, P.higherAt w G (shiftedParent 1 (P.mixParent y)) x (P.mixFree y)
  rw [tensor_term a₀ lγ,← P.higherAt_sum]
  rfl

include s₀ p hσ

theorem mixedClassicalRoot_labelled (o : ℕ) :
    Labelled (Grid.torus n m l) P.mixSite (16*min α γ) o (flatClassicalPrice w α A γ J o)
      0 (P.parentCell x) ∅ (P.mixedClassicalRoot w D G σ x) := by
  have z := (P.mixedRoot_labelled x w (tensor_bound a₀ lγ) lγ o).reduce
    (mul_le_mul_of_nonneg_left (min_le_right α γ) (by norm_num : (0:ℝ) ≤ 16))
  have h (i) (hi : i ∈ Icc 3 10) :
      Labelled (Grid.torus n m l) P.mixSite (16*min α γ) o (flatRootPrice w i α A o)
        0 (P.parentCell x) ∅ (P.mixedRoot w (G 0 i) x) := by
    obtain ⟨u,v⟩ := mem_Icc.mp hi
    have d := s₀ 0 i (by unfold Local.Listed; omega) (by simp; omega)
    exact (P.mixedRoot_labelled x w d p o).reduce
      (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num))
  have t := Labelled.sum (E := fun i => flatRootPrice w i α A o) (Icc 3 10) h
  exact z.add ((t.scale σ).enlarge (mul_le_of_le_one_left t.price hσ))

def flatForcePrice (w : Window k) (α A γ J : ℝ) (r : ℕ) :=
  flatClassicalPrice w α A γ J (r+1) * packedShellPrice 8 (((k:ℝ)+1)^3)
    (16*min α γ - 2*(6*min α γ)) 3

theorem mixedClassical_gradient (r : ℕ) :
    Positioned (Grid.torus n m l) P.mixSite P.location (6*min α γ) r
      (flatForcePrice w α A γ J r) 0 (fun y i => grad (.inl i) (P.mixedClassical w D G σ) y) := by
  rw [P.mixedClassical_eq w a₀ lγ]
  have m := lt_min p lγ
  intro i
  exact P.child_packed.gradient (by positivity : 0 < 6*min α γ) (by linarith)
    (flatClassicalPrice_nonneg ..)
    (fun x => P.mixedClassicalRoot_labelled x w s₀ p a₀ lγ hσ (r+1)) (.inl i)

end KSVacuum.Haar.Forest.Rect.Mesh
