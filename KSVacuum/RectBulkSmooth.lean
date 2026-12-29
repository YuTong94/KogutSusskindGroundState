import KSVacuum.RectBulkMass

/-!
# Smoothness of every lower order interaction throughout the physical stationary chart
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
open Real
open Perturbed.Variance
variable (hu : u ∈ closedBall 0 (freeRadius w α A γ J B))

theorem window_coords (α A γ J B : ℝ) (h : u ∈ closedBall 0 (freeRadius w α A γ J B)) :
    P.bundle u ∈ coords w.free P.Residual :=
  P.bundle_cube w ((below_core ..).trans_lt w.core_lt) h

include b

theorem jac_smooth (α A γ J B : ℝ)
    (h : u ∈ closedBall 0 (freeRadius w α A γ J B)) :
    ContDiffAt ℝ ∞ (P.logJac V w) u := by
  apply contDiffAt_infty.mpr
  intro n'
  exact P.log_density_family (B := fun _ => V) (y := P.bundle) (fun _ => .const _)
    (contDiffAt_pi.mp P.bundle.contDiff.contDiffAt) w
    ⟨b,P.window_coords w u α A γ J B h⟩ n'

include hu

include s₀ p in
theorem interaction_smooth {j : ℕ} (hj : j ∈ Finset.Icc 1 4) :
    ContDiffAt ℝ ∞ (P.interaction G V w j) u := by
  have c := P.fields_family (B := fun _ => V) (y := P.bundle) (z := u)
    (fun _ => .const _) (contDiffAt_pi.mp P.bundle.contDiff.contDiffAt) w
    ⟨b,P.window_coords w u α A γ J B hu⟩
  apply contDiffAt_infty.mpr
  intro n'
  apply ContDiffAt.sum
  intro d hd
  rw [mem_Icc] at hj hd
  exact Jets.entry_smooth c (s₀ j d (by unfold Local.Listed; omega) (by simp; omega)) p n'

include s₀ p in
theorem lower_smooth (i : ℕ) : ContDiffAt ℝ ∞ (P.lowerTerms G V w i) u := by
  unfold lowerTerms
  split
  · exact (P.interaction_smooth V w s₀ p b u hu (by decide : 1 ∈ Finset.Icc 1 4)).sub
      (P.jac_smooth V w b u α A γ J B hu)
  split
  · exact P.interaction_smooth V w s₀ p b u hu (by rw [mem_Icc]; omega)
  exact contDiffAt_const

include s₀ p cells lγ in
theorem leading_smooth :
    ContDiffAt ℝ ∞ (P.classical w D G 1 V) u :=
  contDiffAt_infty.mpr fun n' => P.classical_smooth s₀ p cells lγ w b
    (P.window_coords w u α A γ J B hu) 1 n'

end KSVacuum.Haar.Forest.Rect.Mesh
