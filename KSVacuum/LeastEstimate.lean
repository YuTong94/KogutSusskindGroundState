import KSVacuum.IndependentRecords

/-!
# Selecting the lowest reported energy

An infinite score denotes failure. Tie breaking uses a minimum of
the observed scores. A threshold θ is used in the proof alone.
-/

noncomputable section
open Finset
open scoped Classical
namespace KSVacuum.Measurement

structure Trial (α E : Type) [Fintype α] [NormedAddCommGroup E] where
  law : Law α
  score : α → WithTop ℝ
  state : α → E
  unit : ∀ y, ‖state y‖ = 1

namespace Trial
variable {E α κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype α]
  [Fintype κ] [Nonempty κ] (x : Trial α E) (w : κ → Trial α E)
  (v : E) (θ : ℝ)

def ground (y : α) : ℝ := if x.score y ≤ θ then weight v (x.state y) else 0
def loss (y : α) : ℝ := if x.score y ≤ θ then 1-weight v (x.state y) else 0

theorem ground_le (h : ‖v‖ = 1) (y : α) : x.ground v θ y ≤ 1 := by
  unfold ground
  split
  · exact overlap_le h (x.unit y)
  norm_num

theorem loss_nonneg (h : ‖v‖ = 1) (y : α) : 0 ≤ x.loss v θ y := by
  unfold loss
  split
  · exact sub_nonneg.mpr (overlap_le h (x.unit y))
  rfl

def best (y : κ → α) : κ := (univ.exists_min_image (fun i => (w i).score (y i)) univ_nonempty).choose

omit [InnerProductSpace ℂ E] in
theorem best_le (y : κ → α) (i : κ) :
    (w (best w y)).score (y (best w y)) ≤ (w i).score (y i) :=
  (univ.exists_min_image (fun j => (w j).score (y j)) univ_nonempty).choose_spec.2 i (mem_univ _)

def pass (y : κ → α) : Prop := (w (best w y)).score (y (best w y)) ≠ ⊤
def output (y : κ → α) := (w (best w y)).state (y (best w y))

omit [InnerProductSpace ℂ E] in
theorem output_unit (y : κ → α) : ‖output w y‖ = 1 := (w _).unit _

def jointWeight (y : κ → α) := if pass w y then weight v (output w y) else 0

theorem joint_nonneg (y : κ → α) : 0 ≤ jointWeight w v y := by
  unfold jointWeight weight
  split <;> positivity

theorem selection (h : ‖v‖ = 1) (i : κ) (y : κ → α) :
    (w i).ground v θ (y i) - ∑ j, (w j).loss v θ (y j) ≤ jointWeight w v y := by
  have t (j : κ) (_ : j ∈ univ) := (w j).loss_nonneg v θ h (y j)
  by_cases a : (w i).score (y i) ≤ θ
  · have e := (best_le w y i).trans a
    have hp : pass w y := by
      intro b
      exact WithTop.not_top_le_coe θ (b ▸ e)
    rw [jointWeight,ite_eq_left hp]
    have u := single_le_sum t (mem_univ (best w y))
    rw [loss,ite_eq_left e] at u
    unfold output
    linarith only [u,(w i).ground_le v θ h (y i)]
  rw [ground,ite_eq_right a]
  exact (sub_nonpos.mpr (sum_nonneg t)).trans (joint_nonneg w v y)

omit [Nonempty κ] in
def records : Law (κ → α) := Law.joint fun i => (w i).law

theorem expected (h : ‖v‖ = 1) (i : κ) :
    (w i).law.mean ((w i).ground v θ) - ∑ j, (w j).law.mean ((w j).loss v θ) ≤
      (records w).mean (jointWeight w v) := by
  have a := (records w).mean_mono (selection w v θ h i)
  rw [Law.mean_sub,(records w).mean_sum (f := fun y j => (w j).loss v θ (y j))] at a
  have m (j : κ) (f : α → ℝ) :
      (records w).mean (fun y => f (y j)) = (w j).law.mean f :=
    Law.marginal (fun k => (w k).law) j f
  rw [m i ((w i).ground v θ)] at a
  simp_rw [fun j => m j ((w j).loss v θ)] at a
  exact a

end Trial
end KSVacuum.Measurement
