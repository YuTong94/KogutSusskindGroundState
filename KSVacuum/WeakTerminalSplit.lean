import KSVacuum.WeakTerminalGauge
import KSVacuum.WeakTerminalSeam

/-!
# Joint law of the removed tree gauges, one Haar closure and residual links
-/

noncomputable section
open Finset MeasureTheory Real
open scoped Quaternion Classical
namespace KSVacuum.Weak.TerminalChart

open Haar Physical Coordinates
variable {L n : ℕ} (hl : 0 < L) (hn : 0 < n)

open MeasureTheory.Measure

abbrev DataLaw (L n : ℕ) := product probability (Branches L n)
abbrev ValuesLaw (hl : 0 < L) (n : ℕ) := product probability (Labels hl n)

def cuts (hl : 0 < L) (hn : 0 < n) (U : Terminal L n) :=
  (trees hl U, U ∘ residualBond hl hn)

def fixed (hl : 0 < L) (hn : 0 < n) (U : Terminal L n) : Remain hl n → GroupQ :=
  act hl U (gauges hl (trees hl U))⁻¹ ∘ residualBond hl hn

def extract (hl : 0 < L) (hn : 0 < n) (U : Terminal L n) :=
  (trees hl U, close hl (fixed hl hn U))

theorem cuts_law :
    MeasurePreserving (cuts hl hn) (product probability (Bond L n))
      ((DataLaw L n).prod (product probability (Remain hl n))) := by
  have h : MeasurePreserving (fun U : Terminal L n => U ∘ coordinates hl hn)
      (product probability (Bond L n)) (product probability (Address hl n)) :=
    (measurePreserving_piCongrLeft (fun _ => probability) (coordinates hl hn)).symm
      (MeasurableEquiv.piCongrLeft (fun _ => GroupQ) (coordinates hl hn))
  exact (measurePreserving_sumPiEquivProdPi (X := fun _ : Address hl n => GroupQ)
    (fun _ => probability)).comp h

theorem fixed_law :
    MeasurePreserving (fun U : Terminal L n => (trees hl U,fixed hl hn U))
      (product probability (Bond L n)) ((DataLaw L n).prod (product probability (Remain hl n))) := by
  let a (b : Data L n) (i : Remain hl n) := gauges hl b (src (residualBond hl hn i))
  let t (b : Data L n) (i : Remain hl n) := gauges hl b (dst hl (residualBond hl hn i))
  have g : Measurable a :=
    Measurable.of_eval fun i => gauges_meas hl (src (residualBond hl hn i))
  have f : Measurable t :=
    Measurable.of_eval fun i => gauges_meas hl (dst hl (residualBond hl hn i))
  have z := (dependent_frames probability (μ := DataLaw L n) g f).comp (cuts_law hl hn)
  have e (U : Terminal L n) :
      fixed hl hn U = reframe (a (trees hl U)) (t (trees hl U)) (U ∘ residualBond hl hn) := by
    funext i
    simp only [fixed,Function.comp_apply,act,Pi.inv_apply,inv_inv]
    rfl
  simp_rw [e]
  exact z

theorem extract_law :
    MeasurePreserving (extract hl hn) (product probability (Bond L n))
      ((DataLaw L n).prod (probability.prod (ValuesLaw hl n))) :=
  ((MeasurePreserving.id (DataLaw L n)).prod (close_law hl)).comp (fixed_law hl hn)

end KSVacuum.Weak.TerminalChart
