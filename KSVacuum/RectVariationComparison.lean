import KSVacuum.RectVariationScale

/-!
# A tolerance for every classical interpolation on one finite window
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

def classicalBound (w : Window k) (α A γ J : ℝ) (r : ℕ) :=
  classicalCost k r α (jetConstant w r) A γ J

def reachAt (w : Window k) (α A γ J ε : ℝ) (r : ℕ) :=
  buffer (min α γ) (classicalBound w α A γ J r) ε

def marginAt (w : Window k) (α A γ J ε : ℝ) (r S : ℕ) :=
  precision w (classicalBound w α A γ J (r+1)) ε S

def depthAt (w : Window k) (α A γ J B : ℝ) :=
  let ε := tolerance w α A γ J B
  ⌈trialWidth w α A γ J B⌉₊ + max (reachAt w α A γ J ε 1) (reachAt w α A γ J ε 2)

def curvatureLimit (w : Window k) (α A γ J B : ℝ) :=
  let ε := tolerance w α A γ J B
  let S := depthAt w α A γ J B
  min w.parent (min (marginAt w α A γ J ε 1 S) (marginAt w α A γ J ε 2 S))

attribute [local irreducible] classicalCost trialWidth tolerance

include bB in
theorem curvatureLimit_pos (w : Window k) (α A γ J : ℝ) :
    0 < curvatureLimit w α A γ J B := by
  have e := tolerance_pos bB w α A γ J
  unfold curvatureLimit marginAt
  exact lt_min w.parent_pos (lt_min (precision_pos _ _ e _) (precision_pos _ _ e _))

theorem curvatureLimit_le (w : Window k) (α A γ J B : ℝ) :
    curvatureLimit w α A γ J B ≤ w.parent := by
  unfold curvatureLimit
  exact min_le_left _ _

include s₀ p lγ a₀ b₀ hσ in
theorem classical_close [NeZero r] {S : ℕ}
    (j : Fin r → P.Scalar) (a : Fin r) (e : 0 < ε) (s : FitsWindow n m l S)
    (q : δ ≤ marginAt w α A γ J ε r S)
    (r₀ : P.siteDist v (j a) + reachAt w α A γ J ε r ≤ S) (h : ‖u‖ ≤ w.core) :
    |entry (P.classical w D G σ (changeFrame V (align V v))) u j -
      entry (P.classical w D G σ 1) u j| ≤ ε := by
  have h₁ := P.classical_decay s₀ p a₀ lγ (jetBound w r) hσ
  have h₂ := P.classical_stable s₀ p a₀ lγ (jetBound w (r+1)) hσ
  exact aligned_small_entry h₁ h₂ (lt_min p lγ) b₀ h j a v e s q r₀

end KSVacuum.Haar.Forest.Rect.Mesh
