import KSVacuum.WeakTerminalAntipode
import KSVacuum.UpperTests

/-!
# Almost every free gauge field is reconstructed by a principal angular array
-/

noncomputable section
open Finset MeasureTheory Real
open scoped Quaternion Classical
namespace KSVacuum.Weak.TerminalChart

open Haar Physical Coordinates
variable {L n : ℕ} (hl : 0 < L) (hn : 0 < n)

def logComponents (q : ℍ) : Fin 3 → ℝ := ![q.imI,q.imJ,q.imK]

def logarithms (v : Values hl n) : Space hl (Fin n) :=
  WithLp.toLp 2 (fun i => logComponents (angularLog (reprQ (v (i.1,i.2.1)))) i.2.2)

theorem angle_log (v : Values hl n) (j : Fin n) (s : Slot hl) :
    angle hl (logarithms hl v) j s = angularLog (reprQ (v (j,s))) := by
  ext
  · exact (angularLog_spec (repr_unit _)).1.symm
  · rfl
  · rfl
  rfl

theorem rotates_log (v : Values hl n) : rotations hl (logarithms hl v) = v := by
  funext i
  apply Subtype.ext
  change reprQ (rotations hl (logarithms hl v) i) = reprQ (v i)
  rw [rotation_angle,angle_log]
  exact (angularLog_spec (repr_unit _)).2.2

theorem values_ae :
    ∀ᵐ v ∂product probability (Labels hl n), principal hl (logarithms hl v) := by
  have h : ∀ᵐ v ∂product probability (Labels hl n), ∀ i, roundDistance (reprQ (v i)) < 2*π :=
    ae_all_iff.mpr fun i =>
      (measurePreserving_eval (fun _ : Labels hl n => probability) i).quasiMeasurePreserving.ae
        principal_ae
  filter_upwards [h] with v a
  intro j s
  rw [angle_log,(angularLog_spec (repr_unit _)).2.1]
  exact a _

end KSVacuum.Weak.TerminalChart
