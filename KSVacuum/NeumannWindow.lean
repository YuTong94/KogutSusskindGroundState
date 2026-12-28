import KSVacuum.NeumannDisplacement
import KSVacuum.NeumannTruncate
import KSVacuum.PinWindow

/-!
# Enumerating the free coordinates for the conditional probability product
-/

noncomputable section
open MeasureTheory Set Finset Real
namespace KSVacuum.Neumann

variable {I : Type}

open Cube ProbabilityTheory
open scoped ProbabilityTheory
variable [Fintype I]

def order (I : Type) [Fintype I] := Fintype.equivFin I

def probe (n : ℕ) (x : I → ℝ) : ℝ :=
  if h : n < Fintype.card I then x ((order I).symm ⟨n,h⟩) else 0

def previous (I : Type) [Fintype I] (n : ℕ) := {i : I | ((order I) i).val < n}

theorem probe_eq {n : ℕ} (hn : n < Fintype.card I) (x : I → ℝ) :
    probe n x = x ((order I).symm ⟨n,hn⟩) := by simp [probe, hn]

theorem probe_measurable {n : ℕ} (hn : n < Fintype.card I) :
    Measurable (probe n : (I → ℝ) → ℝ) := by
  rw [show (probe n : (I → ℝ) → ℝ) = (fun x => x ((order I).symm ⟨n,hn⟩)) from
    funext (probe_eq hn)]
  exact measurable_pi_apply _

def event (m : I → ℝ) (u : ℝ) := box (inside (probe (I := I)) (fun n => probe n m) u)

theorem event_eq (m : I → ℝ) (u : ℝ) {n : ℕ} (hn : n ≤ Fintype.card I) :
    event m u n = window m u (previous I n) := by
  ext x
  change (∀ j < n, |probe j x - probe j m| ≤ u) ↔ (∀ i, (order I i).val < n → |x i - m i| ≤ u)
  constructor
  · intro h i hi
    simpa [probe, (order I i).isLt] using h _ hi
  intro h j hj
  rw [probe_eq (hj.trans_le hn), probe_eq (hj.trans_le hn)]
  exact h _ (by simpa using hj)

theorem all_eq (m : I → ℝ) (u : ℝ) :
    event m u (Fintype.card I) = window m u Set.univ := by
  rw [event_eq _ _ le_rfl, show previous I (Fintype.card I) = Set.univ from
    eq_univ_of_forall (fun i => (order I i).isLt)]

theorem window_measurable (m : I → ℝ) (u : ℝ) (s : Set I) :
    MeasurableSet (window m u s) := by
  simp only [window, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply i).sub_const _))
      measurable_const

variable {m : I → ℝ} {B : Box I} {u : ℝ}

theorem event_law (U : Fn I) (hm : m ∈ B.carrier) (hu : 0 < u) {n : ℕ}
    (hn : n ≤ Fintype.card I) :
    (B.law U)[|event m u n] = (Box.truncate hm hu (previous I n)).law U := by
  rw [event_eq m u hn]
  exact Box.conditional U (window_measurable ..) (Box.truncate_box ..)

end KSVacuum.Neumann
