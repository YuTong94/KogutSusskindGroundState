import KSVacuum.CoverKernelCompactTests

/-!
# The conditional test integral at one descending step
-/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

open ProbabilityTheory Set
open scoped ProbabilityTheory

namespace GridRun
variable {X Y n : ℕ} [NeZero X] [NeZero Y] {c B β : ℝ}
  {i j : ℕ} {scale : ℕ → ℝ} {ρ : ℝ}
variable {t : GridRun X Y c B β n} {α A : ℝ} {G : ℕ → Entries}
  {scalar price : ℕ → ℝ}
  (s : t.HistorySteps α A ρ scale G scalar price)
variable {f : (t.level i).Links → ℝ≥0∞}

def observe (t : GridRun X Y c B β n) (scale : ℕ → ℝ) (ρ : ℝ) (i j : ℕ)
    (f : (t.level i).Links → ℝ≥0∞) :=
  (t.interval scale ρ i j).indicator (fun q => f (q i))

theorem observe_measurable (j : ℕ) (m : Measurable f) :
    Measurable (t.observe scale ρ i j f) :=
  (m.comp (measurable_pi_apply i)).indicator (t.interval_measurable ..)

theorem observe_write (v : i ≤ j) (q : t.Path) (y : (t.level (j+1)).Links) :
    t.observe scale ρ i (j+1) f (t.write (j+1) (y,q)) =
      if y ∈ (t.level (j+1)).good ρ (scale (j+1)) then t.observe scale ρ i j f q else 0 := by
  unfold observe
  by_cases h : y ∈ (t.level (j+1)).good ρ (scale (j+1))
  · by_cases b : q ∈ t.interval scale ρ i j
    · rw [indicator_of_mem ((t.interval_write scale ρ v q y).mpr ⟨b,h⟩),
        ite_eq_left h,indicator_of_mem b,write,Function.update_of_ne (Nat.lt_succ_of_le v).ne]
    rw [indicator_of_notMem (fun e => b ((t.interval_write scale ρ v q y).mp e).1),
      ite_eq_left h,indicator_of_notMem b]
  rw [indicator_of_notMem (fun e => h ((t.interval_write scale ρ v q y).mp e).2),
    ite_eq_right h]

namespace HistorySteps

theorem observe_top (hi : i ≤ n) (y : (t.level i).Links) (f : (t.level i).Links → ℝ≥0∞) :
    (∫⁻ q, t.observe scale ρ i i f q ∂s.descend i hi y) =
      ((t.level i).good ρ (scale i)).indicator f y := by
  calc
    _ = ∫⁻ _q, ((t.level i).good ρ (scale i)).indicator f y ∂s.descend i hi y := by
      apply lintegral_congr_ae
      filter_upwards [s.descend_fixed hi y] with q h
      simp only [observe,indicator,t.interval_one,h]
    _ = _ := by simp

theorem observe_step (v : i ≤ j) (hj : j < n) (y : (t.level (j+1)).Links) (m : Measurable f) :
    (∫⁻ q, t.observe scale ρ i (j+1) f q ∂s.descend (j+1) hj y) =
      if y ∈ (t.level (j+1)).good ρ (scale (j+1)) then
        ∫⁻ x, ∫⁻ q, t.observe scale ρ i j f q ∂s.descend j hj.le x
          ∂(s.step j hj).reference y else 0 := by
  rw [s.descend_next hj y (observe_measurable _ m)]
  split
  · rename_i h
    simp only [observe_write v,ite_eq_left h]
  rename_i h
  simp only [observe_write v,ite_eq_right h,lintegral_zero]

end HistorySteps
end GridRun

end KSVacuum.Haar.Forest.Rect.Mesh
