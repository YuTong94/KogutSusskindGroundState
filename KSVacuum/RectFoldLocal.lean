import KSVacuum.RectFoldFace
import KSVacuum.RectFillFixed

/-!
# Pointwise control by nearby curvature without a global smallness condition
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Folding

variable {k n m l r t R N M T : ℕ}
variable {x y z : Vert N M T} (i : Fin 3)
variable (P : Mesh k N M T n m l) (v : Vert n m l) (s : P.Star) (p : Port)
variable (U : Edge N M T → GroupQ) (j : Fin 3) {a b : ℤ} {δ : ℝ}
variable [NeZero N] [NeZero M] [NeZero T]

omit [NeZero N] [NeZero M] [NeZero T] in
theorem pull_face (h : i ≠ j) :
    face (links U x r) y i j =
      error U (point r x y) i j (length r x y i) (length r x y j) := by
  simp only [face,links,point_step,transverse i j h,transverse j i (Ne.symm h),error]

def LocalBound (x : Vert N M T) (r : ℕ) (δ : ℝ) :=
  ∀ y, Near r x y → ∀ i j, face U y i j ≤ δ

theorem pull_curvature (h : LocalBound U x (4*r+2) δ) (q : 0 ≤ δ) :
    Curvature (links U x r) δ := by
  refine ⟨q,fun y i j => ?_⟩
  change face _ _ _ _ ≤ _
  by_cases p : i = j
  · rwa [p,face,dist_self]
  rw [pull_face i U j p]
  exact signed_face _ _ _ (length_small _) (length_small _) q
    (fun z a => h z (point_range.trans a) _ _)

variable [NeZero n] [NeZero m] [NeZero l]

def radius (k : ℕ) := 32*k + 26

def defect (e : Edge N M T) :=
  dist (P.routing.fixed U e) (P.routing.fixed (P.reference (P.block U)) e)

theorem local_control (e : Edge N M T) (h : LocalBound U e.1 (radius k) δ) (q : 0 ≤ δ) :
    defect P U e ≤ gaugeCost k * δ := by
  rw [defect,P.fixed_error_local e (agrees U)]
  apply P.fixed_close
  apply pull_curvature _ _ q
  simpa only [show 4*(8*k+5+1)+2 = radius k by unfold radius; omega] using h

end KSVacuum.Haar.Forest.Rect.Folding
