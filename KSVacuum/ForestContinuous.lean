import KSVacuum.RectFillMetric

/-!
# Continuity of the gauge-fixed representative
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
namespace KSVacuum.Haar.Forest

open Rect
variable {V E : Type} {t : Tree V} (L : Routing t E) {U W : E → GroupQ} {ε : ℝ}

theorem Routing.oriented_cont (i : t.Inside) :
    Continuous (fun U : E → GroupQ => L.oriented U i) := by
  by_cases h : L.forward i = true
  · simp only [oriented,h,ite_true]
    exact continuous_apply _
  simp only [oriented,ite_eq_right h]
  exact (continuous_apply _).inv

theorem Routing.gauge_cont (v : V) :
    Continuous (fun U : E → GroupQ => t.gauge (L.oriented U) v) := by
  induction v using (measure t.d).wf.induction with
  | h v ih =>
    by_cases hv : t.d v = 0
    · simp only [t.at_root _ v hv]
      exact continuous_const
    have e (U : E → GroupQ) := t.at_step (L.oriented U) ⟨v,hv⟩
    simp only at e
    simp only [e]
    exact (L.oriented_cont _).mul (ih _ (t.drop v hv))

theorem Routing.fixed_cont (e : E) :
    Continuous (fun U : E → GroupQ => L.fixed U e) :=
  ((L.gauge_cont _).inv.mul (continuous_apply _)).mul (L.gauge_cont _)

end KSVacuum.Haar.Forest
