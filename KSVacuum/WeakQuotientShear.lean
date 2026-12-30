import KSVacuum.WeakQuotientRedundant

/-!
# Change the internal potentials by a retained-coordinate translation
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology
open scoped Classical
namespace KSVacuum.QuotientVolume.Interval

open Haar KSVacuum.QuotientVolume.Circle
variable {N M S d : ℕ} {hn : 0 < N} {hm : 0 < M}

namespace Anchors

variable (a : Anchors hn hm) (hd : 0 < d) {f : P M S → (a.Lost S d → ℝ)}

def changed (q : Measurable f) : P N (S*d) ≃ᵐ (a.Lost S d → ℝ) × P M S :=
  (a.factor S hd).trans (MeasurableEquiv.prodComm.trans
    ((Weak.Gaussian.center (fun y => -f y) q.neg).trans MeasurableEquiv.prodComm))

theorem changed_law (q : Measurable f) :
    MeasurePreserving (a.changed hd q) volume (volume.prod volume) :=
  Measure.measurePreserving_swap.comp
    ((Weak.Gaussian.center_law _ q.neg).comp
      (Measure.measurePreserving_swap.comp (a.factor_law S hd)))

theorem changed_apply (q : Measurable f) (u : P N (S*d)) :
    a.changed hd q u =
      ((a.factor S hd u).1 + f (a.factor S hd u).2,(a.factor S hd u).2) := by
  rw [← sub_neg_eq_add]
  rfl

variable {a}
theorem Crossings.place_add (w : a.Crossings) (d : ℕ) (y z : Data M S) :
    w.place d (y+z) = w.place d y + w.place d z := by
  funext s
  obtain ⟨t,e|v,c⟩ := s <;> simp only [Crossings.place,Pi.add_apply] <;> split <;> simp

theorem Crossings.place_meas (w : a.Crossings) (S d : ℕ) :
    Measurable (w.place (S := S) d) := by
  apply Measurable.of_eval
  rintro ⟨t,e|v,c⟩ <;> simp only [Crossings.place] <;>
    split <;> first | exact measurable_const | exact measurable_pi_apply _

theorem shift_meas (τ : Fin S → Fin S) (R : Twist S) :
    Measurable (Circle.shift hn τ R) := by
  have u : Measurable (fun g : P N S => (sections hn τ R).symm (g,0)) :=
    (sections hn τ R).symm.measurable.comp (measurable_id.prodMk measurable_const)
  have b : representative hn (0 : Angles hn S) = 0 := by
    funext s
    unfold representative
    split <;> rfl
  simp only [sections_inverse,b,zero_add] at u
  exact u

end Anchors

end KSVacuum.QuotientVolume.Interval
