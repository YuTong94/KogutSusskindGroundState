import KSVacuum.VarianceRootLabelledHaar
import KSVacuum.VarianceRootLabelledMorse

/-!
# Flat mixed jets of the complete lower action and Haar root family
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

def flatInteractionPrice (w : Window k) (α A : ℝ) (r i : ℕ) :=
  ∑ d ∈ Icc 2 (10-2*(i+1)), flatRootPrice w d α A r

def flatRawPrice (w : Window k) (α A : ℝ) (r : ℕ) :=
  max (boundedOrders (flatInteractionPrice w α A r) 3) (max (flatHaarPrice w α r) 0)

theorem flatRaw_nonneg (w : Window k) (α A : ℝ) (r : ℕ) : 0 ≤ flatRawPrice w α A r :=
  (le_max_right ..).trans (le_max_right ..)

attribute [local irreducible] flatHaarPrice flatRootPrice

include s₀ p

theorem mixedInteraction_labelled (r : ℕ) (ho : o ≤ 3) :
    Labelled (Grid.torus n m l) P.mixSite (16*α) r (flatInteractionPrice w α A r o)
      0 (P.parentCell x) ∅ (mix (fun y => P.interactionRoot w G
        (shiftedParent 1 (bundleParent n m l y)) (o+1) x)) := by
  apply Labelled.sum (F := fun d => P.mixedRoot w (G (o+1) d) x)
    (E := fun d => flatRootPrice w d α A r) (Icc 2 (10-2*(o+1)))
  intro d hd
  have y := s₀ (o+1) d (by rw [mem_Icc] at hd; unfold Local.Listed; omega) (by simp)
  exact P.mixedRoot_labelled x w y p r

theorem mixedRaw_labelled (r o : ℕ) (a : P.RawRoot) :
    Labelled (Grid.torus n m l) P.mixSite (16*α) r (flatRawPrice w α A r)
      0 (P.location (P.rawLabel a)) ∅
      (mix (fun y => P.rawTerm w G (shiftedParent 1 (bundleParent n m l y)) a o)) := by
  rw [rawLabel,P.representative_location]
  cases a with
  | inl x =>
    by_cases e : o ≤ 3
    · simp only [rawTerm,Sum.elim_inl,ite_eq_left e]
      exact (P.mixedInteraction_labelled x w s₀ p r e).enlarge
        ((order_le e (flatInteractionPrice w α A r)).trans (le_max_left ..))
    simp only [rawTerm,Sum.elim_inl,ite_eq_right e]
    exact Labelled.zero.enlarge (flatRaw_nonneg ..)
  | inr b =>
    by_cases e : o = 0
    · simp only [rawTerm,Sum.elim_inr,ite_eq_left e]
      have y := (P.mixedDensity_labelled w p b r).scale (-1)
      rw [abs_neg,abs_one,one_mul] at y
      exact y.enlarge ((le_max_left ..).trans (le_max_right ..))
    simp only [rawTerm,Sum.elim_inr,ite_eq_right e]
    exact Labelled.zero.enlarge (flatRaw_nonneg ..)

end KSVacuum.Haar.Forest.Rect.Mesh
