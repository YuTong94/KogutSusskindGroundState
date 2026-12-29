import KSVacuum.CoarseFrameBandWidth
import KSVacuum.RootedJetGridGeometric

/-!
# A simultaneous band schedule on every level of the actual descending chain
-/

noncomputable section
open Finset
open scoped Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh.Band

variable {X Y n K : ℕ} [NeZero X] [NeZero Y]
  {c B β A b : ℝ} {z : ℕ → ℝ}

theorem schedule (t : GridRun X Y c B β n) (s : t.Spacings z) (p : 0 < z 0)
    (u : ∀ i, ∀ a : i < n, (t.move i a).k ≤ K)
    (a : 0 ≤ A) (q : 0 < c) (g : Budget A c K b) (e : z n ≤ b)
    (d : 2 ≤ c*((t.level n).T*z n)) :
    (∀ i, ∀ h : i < n, Room (t.move i h).k (t.level i).T (t.level (i+1)).T
      (width A (z i)) (width A (z (i+1))) (pad A (z i))) ∧
    width A (z n) ≤ (t.level n).T/8 := by
  have f (i : ℕ) (h : i ≤ n) : 20*(width A (z i) + 2) < (t.level i).T := by
    apply g.fits a q (t.positive s p h) ((t.growing s p h le_rfl).trans e)
    rw [t.time_length s h,← t.time_length s (le_refl n)]
    exact d
  refine ⟨?_,by have := f n le_rfl; omega⟩
  intro i h
  exact ⟨f i h.le,f (i+1) h,g.step a (t.positive s p h.le)
    (t.move i h).P.time.large (u i h) (s i h) ((t.growing s p h le_rfl).trans e)⟩

end KSVacuum.Haar.Forest.Rect.Mesh.Band
