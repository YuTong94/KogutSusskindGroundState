import KSVacuum.WeakTerminalSplit
import KSVacuum.RestrictedAction

/-!
# Integration along the gauge orbits of the terminal tree
-/

noncomputable section
open Finset MeasureTheory Real
open scoped Quaternion Classical
namespace KSVacuum.Weak.TerminalChart

open Haar Physical Coordinates
variable {L n : ℕ} (hl : 0 < L) (hn : 0 < n)

variable {x J : ℝ} (D : RestrictedAction (Bond L n) x J)

def averaged (U : Terminal L n) :=
  ∫ b, D.density (act hl U (gauges hl b)) ∂DataLaw L n

theorem act_meas : Measurable (fun z : Terminal L n × Data L n =>
    act hl z.1 (gauges hl z.2)) := by
  refine Measurable.of_eval fun i => ?_
  exact (((gauges_meas hl (src i)).comp measurable_snd).inv.mul
    ((measurable_pi_apply i).comp measurable_fst)).mul
      ((gauges_meas hl (dst hl i)).comp measurable_snd)

theorem averaged_meas : Measurable (averaged hl D) :=
  ((D.meas.comp (act_meas hl)).stronglyMeasurable.integral_prod_right'
    (ν := DataLaw L n)).measurable

private theorem fixInput {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X × Y → ℝ} (h : Measurable f) (x : X) : Measurable (fun y => f (x,y)) :=
  h.comp (measurable_const.prodMk measurable_id)

theorem density_int (U : Terminal L n) :
    Integrable (fun b => D.density (act hl U (gauges hl b))) (DataLaw L n) := by
  have m : Measurable (fun b : Data L n => D.density (act hl U (gauges hl b))) :=
    fixInput (f := fun z : Terminal L n × Data L n => D.density (act hl z.1 (gauges hl z.2)))
      (D.meas.comp (act_meas hl)) U
  exact (integrable_const (exp J)).mono' m.aestronglyMeasurable
    (Filter.Eventually.of_forall fun b =>
      (Real.norm_of_nonneg (D.bounds (act hl U (gauges hl b))).1).trans_le
        (D.bounds (act hl U (gauges hl b))).2)

theorem averaged_bounds (U : Terminal L n) : averaged hl D U ∈ Set.Icc 0 (exp J) := by
  refine ⟨integral_nonneg fun _ => (D.bounds _).1,?_⟩
  simpa [averaged] using integral_mono (density_int hl D U) (integrable_const (exp J))
    (fun _ => (D.bounds _).2)

variable (fg : ∀ U g, act hl U g ∈ D.good ↔ U ∈ D.good)
include fg

theorem averaged_zero (U : Terminal L n) (t : U ∉ D.good) : averaged hl D U = 0 := by
  have e (b : Data L n) : D.density (act hl U (gauges hl b)) = 0 :=
    Set.indicator_of_notMem (mt (fg U _).mp t) _
  simp [averaged,e]

theorem averaged_pos (U : Terminal L n) (t : U ∈ D.good) : 0 < averaged hl D U := by
  refine (integral_pos_iff_support_of_nonneg (fun _ => (D.bounds _).1) (density_int hl D U)).mpr ?_
  have e : Function.support (fun b : Data L n => D.density (act hl U (gauges hl b))) =
      Set.univ := by
    apply Set.eq_univ_of_forall
    intro b
    change D.density (act hl U (gauges hl b)) ≠ 0
    rw [RestrictedAction.density,Set.indicator_of_mem ((fg U _).mpr t)]
    exact Real.exp_ne_zero _
  rw [e,measure_univ]
  exact zero_lt_one

theorem averaged_bound {S : Terminal L n → ℝ} {E : ℝ}
    (fe : ∀ U ∈ D.good, ∀ g, |D.action (act hl U g) - S U| ≤ E)
    (U : Terminal L n) (t : U ∈ D.good) : |-log (averaged hl D U) - S U| ≤ E := by
  have e (b : Data L n) : D.density (act hl U (gauges hl b)) =
      exp (-D.action (act hl U (gauges hl b))) :=
    Set.indicator_of_mem ((fg U _).mpr t) _
  have lo : exp (-S U - E) ≤ averaged hl D U := by
    have h := integral_mono (integrable_const (exp (-S U - E))) (density_int hl D U)
      (fun b => by
        rw [e,exp_le_exp]
        linarith [(abs_le.mp (fe U t (gauges hl b))).2])
    simpa [averaged] using h
  have hi : averaged hl D U ≤ exp (-S U + E) := by
    have h := integral_mono (density_int hl D U) (integrable_const (exp (-S U + E)))
      (fun b => by
        rw [e,exp_le_exp]
        linarith [(abs_le.mp (fe U t (gauges hl b))).1])
    simpa [averaged] using h
  have a := log_le_log (exp_pos _) lo
  have b := log_le_log ((exp_pos _).trans_le lo) hi
  rw [log_exp] at a b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end KSVacuum.Weak.TerminalChart
