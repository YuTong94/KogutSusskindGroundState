import KSVacuum.RectLiftMinimum

/-!
# Field motion depends only on the free increments near the chosen child edge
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

theorem fields_motion (h : Curvature V₀ (w.parent/2)) (h₀ : ‖u₀‖ ≤ w.core)
    (h₁ : ‖u₁‖ ≤ w.core) (e : Edge N M T) :
    dist (P.fields w V₀ (P.bundle u₀) e) (P.fields w V₀ (P.bundle u₁) e) ≤
      motion w * ‖u₀ - u₁‖ := by
  have m₀ : ‖(0 : Edge n m l → Color)‖ ≤ w.parentRadius := by
    rw [norm_zero]; exact w.radius_pos.le
  simpa only [shifted_zero,sub_zero,norm_zero,max_eq_right (norm_nonneg _)] using
    P.joint_motion w h e h₀ h₁ m₀ m₀

theorem fields_motion_local (h : Curvature V₀ (w.parent/2)) (h₀ : ‖u₀‖ ≤ w.core)
    (h₁ : ‖u₁‖ ≤ w.core) (e : Edge N M T) (hV : Agree (P.parentCell e.1) 9 V₀ V₁)
    (ht : 0 ≤ ε) (hy : ∀ i, Near 5 (P.parentCell e.1) (P.location i) → |u₀ i-u₁ i| ≤ ε) :
    dist (P.fields w V₀ (P.bundle u₀) e) (P.fields w V₁ (P.bundle u₁) e) ≤ motion w * ε := by
  let z (i : P.Scalar) := if Near 5 (P.parentCell e.1) (P.location i) then u₁ i else u₀ i
  have h₂ : ‖z‖ ≤ w.core := by
    apply (pi_norm_le_iff_of_nonneg w.core_pos.le).mpr
    intro i
    dsimp only [z]
    split
    · exact (norm_le_pi_norm _ _).trans h₁
    exact (norm_le_pi_norm _ _).trans h₀
  have h₃ : ‖u₀ - z‖ ≤ ε := by
    refine (pi_norm_le_iff_of_nonneg ht).mpr fun i => ?_
    simp only [Pi.sub_apply,z,Real.norm_eq_abs]
    split
    · exact hy i (by assumption)
    simpa only [sub_self,abs_zero] using ht
  have eq : P.Same (P.parentCell e.1) 5 (P.bundle z) (P.bundle u₁) := by
    intro f g
    funext a
    exact ite_eq_left (show Near 5 (P.parentCell e.1) (P.location (f,a)) from g)
  rw [← P.fields_local w e hV eq]
  exact (P.fields_motion w h h₀ h₂ e).trans (mul_le_mul_of_nonneg_left h₃ (motion_nonneg w))

end KSVacuum.Haar.Forest.Rect.Mesh
