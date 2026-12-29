import KSVacuum.VarianceRootRaw
import KSVacuum.VarianceRootProjections
import KSVacuum.RectHomotopyControl
import KSVacuum.RectBranchLogs

/-!
# Uniform mixed derivatives of the physical lower-action and Haar inputs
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
variable {X₀ : Edge n m l → Color} {u} (bp : Curvature V (w.parent/2))
  (bu : ‖u‖ ≤ w.core) (bx : ‖X₀‖ ≤ w.parentRadius)

def mixedActionPrice (w : Window k) (α A : ℝ) (i n : ℕ) :=
  ∑ d ∈ Icc 2 (10-2*(i+1)), jointPrice w α A d n

def mixedHaarPrice (w : Window k) (n : ℕ) :=
  let C := jetConstant w (n+1)
  max ((n+1).factorial*C * parameterRate k (prefactor (n+1) C)^n)
    ((n+1).factorial*C * (1:ℝ)^n)

def mixedRawPrice (w : Window k) (α A : ℝ) (n : ℕ) :=
  max (max (boundedOrders (fun i => mixedActionPrice w α A i n) 3) (mixedHaarPrice w n)) 0

attribute [local irreducible] jetConstant

include bp bu bx

include s₀ p in
theorem mixed_interaction {i : ℕ} (hi : i ≤ 3) :
    Costed (mixedActionPrice w α A i) (X₀,u)
      (fun y => P.interactionRoot w G (shiftedParent V y.1) (i+1) x y.2) := by
  unfold mixedActionPrice
  apply Costed.finsetSum (K := fun d => jointPrice w α A d)
    (f := fun d => P.jointRoot w (G (i+1) d) V x) (Icc 2 (10-2*(i+1)))
  intro d hd
  have a := s₀ (i+1) d (by rw [mem_Icc] at hd; unfold Local.Listed; omega) (by simp)
  exact ⟨contDiffAt_infty.mpr fun n => P.joint_smooth w x (jetBound w n) bp bu bx a p
    (tensor_nonneg a),fun n => P.joint_bound w x (jetBound w n) bp bu bx a p (tensor_nonneg a)⟩

theorem mixed_haar (a : P.Star ⊕ P.Residual) :
    Costed (mixedHaarPrice w) (X₀,u)
      (fun y => P.haarRoot w (shiftedParent V y.1) a y.2) := by
  unfold mixedHaarPrice
  cases a with
  | inl s =>
    have h (n : ℕ) := P.joint_star w (jetBound w (n+1)) bp bu bx s
    exact ⟨contDiffAt_infty.mpr fun n => (h n).smooth.of_le (by simp),
      fun n => ((h n).bound n (by omega)).trans (le_max_left ..)⟩
  | inr e =>
    have h (n : ℕ) := P.joint_single w (X := X₀) (jetBound w (n+1)) bu e
    exact ⟨contDiffAt_infty.mpr fun n => (h n).smooth.of_le (by simp),
      fun n => ((h n).bound n (by omega)).trans (le_max_right ..)⟩

include s₀ p in
theorem mixed_raw (a : P.RawRoot) (j : ℕ) :
    Costed (mixedRawPrice w α A) (X₀,u)
      (fun y => P.rawTerm w G (shiftedParent V y.1) a j y.2) := by
  have z : Costed (mixedRawPrice w α A) (X₀,u) (fun _ => (0:ℝ)) :=
    (Costed.constant _ (by simp : ‖(0:ℝ)‖ ≤ 0)).mono fun _ => le_max_right ..
  cases a with
  | inl x =>
    by_cases h : j ≤ 3
    · simp only [rawTerm,Sum.elim_inl,ite_eq_left h]
      exact (P.mixed_interaction x V w s₀ p bp bu bx h).mono fun n =>
        (order_le h (fun i => mixedActionPrice w α A i n)).trans
          ((le_max_left ..).trans (le_max_left ..))
    simp only [rawTerm,Sum.elim_inl,ite_eq_right h]
    exact z
  | inr t =>
    by_cases h : j = 0
    · simp only [rawTerm,Sum.elim_inr,ite_eq_left h]
      apply ((P.mixed_haar V w bp bu bx t).smul (-1) le_rfl).mono
      intro n
      rw [abs_neg,abs_one,one_mul]
      exact (le_max_right ..).trans (le_max_left ..)
    simp only [rawTerm,Sum.elim_inr,ite_eq_right h]
    exact z

end KSVacuum.Haar.Forest.Rect.Mesh
