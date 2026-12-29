import KSVacuum.Terminal

/-!
# From the measured regular fraction to a common trace price
-/

noncomputable section
open Real MeasureTheory
namespace KSVacuum.Haar.Forest.Rect.Mesh

namespace FixedStop

/-- The witness W is the restricted mass, with no normalization inside the cut. -/
theorem first_of_log {Z S E F : ℝ} (p : 0 < Z) (g : |log Z-S| ≤ E)
    (h : 1/2 ≤ F) (u : F ≤ 1) : Transfer.FirstScale Z S E (log 2) 0 := by
  have hs := abs_le.mp g
  have a : exp (S-E) ≤ Z := by
    calc
      _ ≤ exp (log Z) := exp_le_exp.mpr (by linarith only [hs.1])
      _ = _ := exp_log p
  have b : Z ≤ exp (S+E) := by
    calc
      _ = exp (log Z) := (exp_log p).symm
      _ ≤ _ := exp_le_exp.mpr (by linarith only [hs.2])
  have e := mul_le_of_le_one_right p.le u
  have f : Z/2 ≤ Z*F := by linarith only [mul_le_mul_of_nonneg_left h p.le]
  refine ⟨Z,Z*F,⟨?_,e.trans b⟩,e,f,?_⟩
  · rw [exp_sub,exp_log zero_lt_two]
    exact (div_le_div_of_nonneg_right a zero_le_two).trans f
  simp

theorem first_of_loss {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {D : Set Ω}
    (m : MeasurableSet D) (h : ν.real Dᶜ ≤ 1/2)
    {Z S E : ℝ} (p : 0 < Z) (g : |log Z-S| ≤ E) :
    Transfer.FirstScale Z S E (log 2) 0 := by
  rw [probReal_compl_eq_one_sub m] at h
  exact first_of_log p g (show 1/2 ≤ ν.real D by linarith only [h]) measureReal_le_one

end FixedStop

end KSVacuum.Haar.Forest.Rect.Mesh
