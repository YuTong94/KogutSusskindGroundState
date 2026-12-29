import KSVacuum.VarianceRootMixedPhysical
import KSVacuum.VarianceRootBudget
import KSVacuum.VarianceRootTransfer

/-!
# Uniform parent derivatives of the actual four rooted coefficients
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
variable {X₀ : Edge n m l → Color}
  (sδ : δ ≤ curvatureLimit w α A γ J B/2)
  (hX : X₀ ∈ ball 0 (chartRadius w α A γ J B))
  (hY : u ∈ ball 0 (sampleClip w α A γ J B/2))


def mixedRadius (w : Window k) (α A γ J B : ℝ) :=
  min (chartRadius w α A γ J B/4) (sampleClip w α A γ J B/4)

def rootProfilePrice (w : Window k) (α A γ J B : ℝ) :=
  mixedRootPrice (multiplicity k*8) (rootRate w α A γ J B) (rootPrice w α A γ J B)
    (bulkMultiplicity k) (mixedRadius w α A γ J B) 3 (mixedInputPrice w α A γ J B)

def parentProfilePrice (w : Window k) (α A γ J B : ℝ) (r : ℕ) :=
  bulkMultiplicity k * |rootProfilePrice w α A γ J B r|

attribute [local irreducible] chartRadius freeRadius curvatureLimit
  rootRate rootPrice mixedRootPrice mixedInputPrice bulkMultiplicity

variable (inside : ‖X₀‖ ≤ chartRadius w α A γ J B / 2)

include inside in
theorem mixed_inside (ca : 0 < chartRadius w α A γ J B) (sa : 0 < sampleClip w α A γ J B)
    (y : P.Joint) (h : y ∈ closedBall (X₀,0) (mixedRadius w α A γ J B)) :
    y.1 ∈ ball 0 (chartRadius w α A γ J B) ∧
      y.2 ∈ ball 0 (sampleClip w α A γ J B/2) := by
  rw [mem_closedBall,dist_eq_norm_sub,mixedRadius,le_min_iff] at h
  have u := (norm_fst_le (y-(X₀,0))).trans h.1
  have v := (norm_snd_le (y-(X₀,0))).trans h.2
  change ‖y.1-X₀‖ ≤ _ at u
  change ‖y.2-(0:P.Scalar → ℝ)‖ ≤ _ at v
  rw [sub_zero] at v
  rw [mem_ball_zero_iff,mem_ball_zero_iff]
  exact ⟨by linarith only [ca,u,inside,norm_le_norm_sub_add y.1 X₀],
    by linarith only [sa,v]⟩

include s₀ p lγ cells bB b₀ size sδ t q₁ q₂ grid hc inside

theorem rootProfile_cost (a : P.BulkRoot) (ho : o ≤ 3) :
    Costed (rootProfilePrice w α A γ J B) X₀
      (fun X => P.bulkRootCoefficient w α A γ J B D G (shiftedParent V X) a o) := by
  have sm := sδ.trans (half_le_self (curvatureLimit_pos bB w α A γ J).le)
  have q := P.physical_split V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀ size sm
  have f := P.classical_well V w s₀ p lγ t (σ := 1) (by simp) q₁ q₂ grid hc cells bB b₀ size sm
  have c := chartRadius_pos bB w α A γ J
  have s : 0 < sampleClip w α A γ J B := f.clip_pos (free_pos bB w α A γ J)
  have m := P.mixed_inside w inside c s
  have y (x : P.Joint) (hx : x ∈ closedBall (X₀,0) (mixedRadius w α A γ J B)) :=
    P.physical_split (shiftedParent V x.1) w s₀ p lγ t q₁ q₂ grid hc cells bB
      (chart_admission V w bB b₀ sδ (mem_ball_zero_iff.mp (m x hx).1).le).self_of_nhds
      size le_rfl
  have z : Perturbed.Variance.Roots.Around P.scalarGrid (multiplicity k*8) (rootRate w α A γ J B)
      (rootPrice w α A γ J B) (bulkMultiplicity k) (mixedRadius w α A γ J B) 3
      (Perturbed.Radial.pin (sampleClip w α A γ J B)) P.bulkRootLabel (X₀,0)
      (fun X => P.bulkInputs w α A γ J B D G (shiftedParent V X))
      (fun X => P.bulkRootInputs w α A γ J B D G (shiftedParent V X)) :=
    ⟨(P.volume 0).2,by positivity,q.decay,q.price,bulkMultiplicity_nonneg k,P.bulk_root_count,
      lt_min (by positivity) (by positivity),fun x hx => (y x hx).split,
      fun x hx j r _ => (y x hx).localized x.2 j r⟩
  exact Perturbed.Variance.Roots.Around.at_origin z (K := mixedInputPrice w α A γ J B)
    (fun x hx j r _ => P.mixed_input V w s₀ p lγ t x.2 q₁ q₂ grid hc cells bB b₀ size sδ
      (m x hx).1 (m x hx).2 j r) a ho

theorem parentProfile_cost (ho : o ≤ 3) :
    Costed (parentProfilePrice w α A γ J B) X₀
      (P.parentProfile w α A γ J B D G V o v) := by
  have q := Costed.finsetBound
    (f := fun a X => P.bulkRootCoefficient w α A γ J B D G (shiftedParent V X) a o)
    (P.rootsAt v) (fun a _ => P.rootProfile_cost V w s₀ p lγ t q₁ q₂ grid hc cells bB b₀
      size sδ inside a ho)
  exact q.mono fun n =>
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (P.rootsAt_count v) (abs_nonneg _))

end KSVacuum.Haar.Forest.Rect.Mesh
