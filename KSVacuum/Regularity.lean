import KSVacuum.Smoothing

/-!
# Smoothness of the full finite-dimensional pin

The link space is first parametrized by an arbitrary normed real vector
space. The finite product of ambient quaternion coordinates gives the
specialization at the end of this file.
-/

noncomputable section
open scoped Quaternion
namespace KSVacuum

def reversal : ℍ →L[ℝ] ℍ where
  toFun := star
  map_add' := star_add
  map_smul' := Quaternion.star_smul
  cont := continuous_star

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def SmoothLinks (U : E → Links) : Prop :=
  ∀ v i, ContDiff ℝ 4 (fun z => U z v i)

namespace SmoothLinks
variable {U : E → Links} (h : SmoothLinks U)
include h

theorem on_segment (v : Site) (i : Axis) (n : ℕ) :
    ContDiff ℝ 4 (fun z => segment (U z) v i n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih =>
    simp only [segment]
    exact ih.mul (h _ _)

theorem on_line (v : Site) (i : Axis) (k : ℤ) :
    ContDiff ℝ 4 (fun z => line (U z) v i k) := by
  by_cases hk : 0 ≤ k
  · simp only [line, hk, ↓reduceIte]
    exact h.on_segment _ _ _
  · simp only [line, hk, ↓reduceIte]
    exact reversal.contDiff.comp (h.on_segment _ _ _)

theorem on_connector (v s : Site) : ContDiff ℝ 4 (fun z => connector (U z) v s) :=
  (h.on_line _ _ _).mul (h.on_line _ _ _)

theorem on_detour (v : Site) (i : Axis) (k : ℤ) (s : Site) :
    ContDiff ℝ 4 (fun z => detour (U z) v i k s) :=
  ((h.on_connector _ _).mul (h.on_line _ _ _)).mul
    (reversal.contDiff.comp (h.on_connector _ _))

theorem on_mean {N K : ℕ} (s : Grid N K) (v : Site) (i : Axis) :
    ContDiff ℝ 4 (fun z => s.mean (U z) v i) := by
  simp only [Grid.mean, avg]
  apply ContDiff.const_smul
  exact ContDiff.sum fun t _ => h.on_detour _ _ _ (offset t)

theorem on_block {N K : ℕ} (s : Grid N K) :
    SmoothLinks (fun z => s.block Smoothing.profile (U z)) := by
  intro v i
  simp only [Grid.block, Smoothing.normalize_eq]
  have hc := Smoothing.normalize_contDiff (fun _ => 0)
  simp only [Smoothing.normalize_eq] at hc
  exact hc.comp (h.on_mean s v i)

theorem on_plan {N M : ℕ} (r : Plan N M) :
    SmoothLinks (fun z => r.reduce Smoothing.profile (U z)) := by
  induction r generalizing U with
  | done => exact h
  | step s tail ih => exact ih (h.on_block s)

theorem on_period {N M : ℕ} (r : Plan N M) (i : Axis) :
    ContDiff ℝ 4 (fun z => r.period Smoothing.profile (U z) i) :=
  (h.on_plan r).on_segment _ _ _

theorem on_pin {N M : ℕ} (r : Plan N M) :
    ContDiff ℝ 4 (fun z => r.pin Smoothing.profile (U z)) :=
  contDiff_const.mul (((h.on_period r .x).sub contDiff_const).norm_sq ℝ |>.add
    (((h.on_period r .y).sub contDiff_const).norm_sq ℝ))

end SmoothLinks
end

instance : Fintype Axis := ⟨{.x,.y}, by intro i; cases i <;> simp⟩

abbrev Lattice (N : ℕ) := Sites N → Axis → ℍ

/-- Periodic extension of the finite array. -/
def onCover {N : ℕ} (hn : 0 < N) (A : Lattice N) : Links :=
  fun v => A (residue hn v.1, residue hn v.2)

theorem residue_add {N : ℕ} (hn : 0 < N) (a : ℤ) :
    residue hn (a+N) = residue hn a := by
  apply Fin.ext
  simp [residue]

theorem onCover_periodic {N : ℕ} (hn : 0 < N) (A : Lattice N) :
    Periodic N (onCover hn A) := by
  intro v i
  cases i <;> simp [onCover, move, residue_add]

theorem smooth_onCover {N : ℕ} (hn : 0 < N) : SmoothLinks (onCover hn) :=
  fun _ _ => contDiff_apply_apply ℝ _ _

theorem pinN_contDiff (m : ℕ) (hm : 1 < m) (N : ℕ) (hn : 0 < N) :
    ContDiff ℝ 4 (fun A : Lattice N => pinN m hm N Smoothing.profile (onCover hn A)) :=
  (smooth_onCover hn).on_pin (Plan.manuscript m hm N).2

end KSVacuum
