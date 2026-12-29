import KSVacuum.WeakTerminalAddresses

/-!
# Moving the unique closing root link into the temporal seam
-/

noncomputable section
open Finset MeasureTheory Real
open scoped Quaternion Classical
namespace KSVacuum.Weak.TerminalChart

open Haar Physical Coordinates
variable {L n : ℕ} (hl : 0 < L) (hn : 0 < n)

open MeasureTheory.Measure

def factor (Ω : GroupQ) (i : Labels hl n) : GroupQ :=
  match i.2 with
  | .inl _ => 1
  | .inr _ => seam Ω i.1

def close (v : Remain hl n → GroupQ) : GroupQ × Values hl n :=
  (v (.inl ()),fun i => v (.inr i) * (factor hl (v (.inl ())) i)⁻¹)

theorem close_link (v : Remain hl n → GroupQ) (i : Remain hl n) :
    assemble hl (close hl v).1 (close hl v).2 (residualBond hl hn i) = v i := by
  rcases i with _|⟨j,e|x⟩
  · simp [residualBond,assemble,seam,close,show n-1+1=n by omega]
  · simp [residualBond,assemble,e.property,close,factor]
  simp [residualBond,assemble,x.property,close,factor]

theorem factor_meas (i : Labels hl n) : Measurable (fun Ω => factor hl Ω i) := by
  rcases i with ⟨j,e|x⟩
  · exact measurable_const
  exact (seam_cont j).measurable

theorem close_law :
    MeasurePreserving (close hl) (product probability (Remain hl n))
      (probability.prod (product probability (Labels hl n))) := by
  have p : MeasurePreserving
      (fun v : Remain hl n → GroupQ => (v (.inl ()),fun i => v (.inr i)))
      (product probability (Remain hl n)) (probability.prod (product probability (Labels hl n))) :=
    ((measurePreserving_piUnique (fun _ : Unit => probability)).prod
      (MeasurePreserving.id _)).comp
        (measurePreserving_sumPiEquivProdPi (X := fun _ : Remain hl n => GroupQ)
          (fun _ => probability))
  let f (Ω : GroupQ) (z : Values hl n) (i : Labels hl n) := z i * (factor hl Ω i)⁻¹
  have b : Measurable (fun z : GroupQ × Values hl n => f z.1 z.2) :=
    measurable_pi_iff.mpr fun i => ((measurable_pi_apply i).comp measurable_snd).mul
      ((factor_meas hl i).comp measurable_fst).inv
  have y (Ω : GroupQ) : MeasurePreserving (f Ω) (product probability (Labels hl n))
      (product probability (Labels hl n)) :=
    measurePreserving_pi (fun _ => probability) (fun _ => probability)
      (fun i => measurePreserving_mul_right probability (factor hl Ω i)⁻¹)
  exact (Haar.fiber (μ := probability) (F := f) b y).comp p

end KSVacuum.Weak.TerminalChart
