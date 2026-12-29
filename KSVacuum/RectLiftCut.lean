import KSVacuum.RectLiftFace
import KSVacuum.RectLiftExterior

/-!
# Sharp comparison of a stationary plaquette with its tree-frame restriction
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace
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
variable {X₀ : Edge n m l → Color}
variable (strict : δ < curvatureLimit w α A γ J B)
variable (sδ : δ ≤ curvatureLimit w α A γ J B/2)
  (hX : ‖X₀‖ ≤ chartRadius w α A γ J B)
open Linearized
open Jets
variable (f₀ : Edge N M T) (X₁ : Edge n m l → Color)
variable (a b' : Fin 3) (d₀ : Edge N M T)
variable {V₀ V₁ : Edge n m l → GroupQ} {u₀ u₁ : P.Scalar → ℝ} {S : ℕ}

omit [NeZero N] [NeZero M] [NeZero T] in
theorem face_local {W : Edge N M T → GroupQ} (h : ∀ e : Edge N M T, Near 1 x e.1 → dist (U e) (W e) ≤ ε) :
    Folding.face U x a b' ≤ Folding.face W x a b' + 4*ε := by
  have t (i j) : dist (U (x,i) * U (x+step i,j)) (W (x,i) * W (x+step i,j)) ≤ ε+ε :=
    (join_dist ..).trans (add_le_add (h _ (.refl _)) (h _ (near_add i)))
  unfold Folding.face
  apply (dist_triangle _ (W (x,a) * W (x+step a,b')) _).trans
  refine (add_le_add (t _ _) ((dist_triangle _ (W (x,b') * W (x+step b',a)) _).trans
    (add_le_add le_rfl ((dist_comm _ _).le.trans (t _ _))))).trans_eq ?_
  ring

def faceLoss (w : Window k) (α A γ J B : ℝ) :=
  4 * motion w * exteriorLoss w α A γ J B

theorem faceLoss_nonneg (w : Window k) (α A γ J B : ℝ) :
    0 ≤ faceLoss w α A γ J B :=
  mul_nonneg (mul_nonneg (by norm_num) (motion_nonneg w)) (exteriorLoss_nonneg ..)

include s₀ p lγ cells bB size t q₁ q₂ grid hc hσ b₀ sδ

theorem cut_estimate
    (h₁ : Curvature (clipped V (P.parentCell x) (S+10)) (curvatureLimit w α A γ J B/2)) :
    Folding.face (P.saddleField w α A γ J B D G σ V) x a b' ≤
      Folding.face (P.saddleField w α A γ J B D G σ (clipped V (P.parentCell x) (S+10))) x a b' +
      faceLoss w α A γ J B * Real.exp (-influenceRate w α A γ J B*S) := by
  let H := align V (P.parentCell x)
  have z : P.saddleField w α A γ J B D G σ (changeFrame V H) = changeFrame (P.saddleField w α A γ J B D G σ V) (P.rootFrame H) :=
    P.fields_covariant H V w s₀ p lγ t hσ q₁ q₂ grid hc cells bB b₀ size
      (sδ.trans (half_le_self (curvatureLimit_pos bB w α A γ J).le))
  have v₀ := (curvature_frame H).mpr (b₀.mono sδ)
  have y₀ := face_local x (P.saddleField w α A γ J B D G σ (changeFrame V H)) a b'
    (P.lift_exterior x w s₀ p lγ t hσ q₁ q₂ grid hc cells bB size v₀ h₁ (clipped_agree V _ _))
  rw [z,Folding.face,face_frame] at y₀
  exact y₀.trans_eq (congrArg (_ + ·) (by unfold faceLoss; ring))

end KSVacuum.Haar.Forest.Rect.Mesh
