import KSVacuum.RectLiftCut

/-!
# Tree-frame increments with constants independent of the cutoff radius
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

def cutRadius (w : Window k) (α A γ J B : ℝ) :=
  min (curvatureLimit w α A γ J B/8) (min (Chart.width/8) (allowance (chartRadius w α A γ J B) Rect.logCost))

include bB in
theorem cut_pos (w : Window k) (α A γ J : ℝ) : 0 < cutRadius w α A γ J B :=
  lt_min (div_pos (curvatureLimit_pos bB w α A γ J) (by norm_num))
    (lt_min (div_pos Chart.width_pos (by norm_num)) (allowance_pos (chartRadius_pos bB w α A γ J) _))

def Mild (v : Vert n m l) (δ : ℝ) (Z : Edge n m l → Color) : Prop :=
  ∀ e R, Near R v e.1 → ‖Z e‖ ≤ Rect.logCost * (2*R*δ)

include b₀

theorem clipped_mild (fit : FitsWindow n m l S) :
    Mild v δ (increment 1 (clipped V v S)) := by
  intro e R h
  have g : dist (clipped V v S e) 1 ≤ 2*R*δ := by
    rcases le_total S R with y | y
    · exact (clipped_small V v b₀ fit e).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast y) zero_le_two) b₀.nonneg)
    rw [clipped,ite_eq_left (h.mono y)]
    exact aligned_small V v b₀ (fit.mono y) e h
  exact (angle_bound _ _).trans (mul_le_mul_of_nonneg_left g logCost_pos.le)

variable (fit : FitsWindow n m l (S+10))
  (inside : 2*((S:ℝ)+10)*δ ≤ cutRadius w α A γ J B)

include fit inside in
theorem clipped_chart :
    let W := clipped V v (S+10)
    Curvature W (curvatureLimit w α A γ J B/2) ∧ shiftedParent 1 (increment 1 W) = W ∧
      ‖increment 1 W‖ ≤ Rect.logCost * (2*((S:ℝ)+10)*δ) ∧
      ‖increment 1 W‖ ≤ chartRadius w α A γ J B := by
  have q : 2*((S:ℝ)+10)*δ ≤ curvatureLimit w α A γ J B/8 := inside.trans (min_le_left ..)
  have r := inside.trans (min_le_right ..)
  have d := b₀.nonneg
  have t₀ : 0 ≤ 2*((S:ℝ)+10)*δ := by positivity
  have u (e) : dist (clipped V v (S+10) e) ((1 : Edge n m l → GroupQ) e) ≤ 2*((S:ℝ)+10)*δ := by
    simpa only [Nat.cast_add,Nat.cast_ofNat,Pi.one_apply] using clipped_small V v b₀ fit e
  have m₀ := increment_norm t₀ u
  refine ⟨(clipped_curvature V v b₀ fit).mono ?_,parent_recovers u ?_,m₀,
    m₀.trans (allowance_bound t₀ (r.trans (min_le_right _ _)))⟩
  · push_cast
    linarith only [q]
  linarith only [Chart.width_pos,r.trans (min_le_left _ _)]

end KSVacuum.Haar.Forest.Rect.Mesh
