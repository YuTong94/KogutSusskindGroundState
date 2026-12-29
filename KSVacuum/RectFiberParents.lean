import KSVacuum.RectFiberVolume
import KSVacuum.ArrayChartGlobal

/-!
# The parent Haar law in oriented star variables
-/

noncomputable section
open Filter Topology NormedSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open StarBlock Atlas
variable {k n m l r N M T : ℕ}
variable (P : Mesh k N M T n m l) (s : P.Star) (j : Fin 6) (z : Sample k)
  (B : Edge n m l → GroupQ) (X : P.Slot → GroupQ) (Y : P.Star → Angles)
variable [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T]
variable (R : P.Residual → GroupQ) (H : P.Internal → GroupQ)
variable (L : Patch k)

def orient : (Edge n m l → GroupQ) ≃ (P.Slot → GroupQ) :=
  (Equiv.piCongrLeft (fun _ => GroupQ) P.stars).symm.trans
    (Equiv.piCongrRight (fun a => signed (!a.2.2)))

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem orient_apply (a : P.Slot) : P.orient B a = outgoingValue B a.1.val a.2 := by
  change signed (!a.2.2) (B (outgoing a.1.val a.2)) = _
  rw [signed_at]
  by_cases e : a.2.2 = true <;> simp [outgoingValue,e]

omit [NeZero n] [NeZero m] [NeZero l] [NeZero N] [NeZero M] [NeZero T] in
theorem orient_target : P.orient B (s,ports j) = P.target s j B := P.orient_apply B _

omit [NeZero N] [NeZero M] [NeZero T] in
theorem orient_law :
    MeasurePreserving P.orient (product probability (Edge n m l)) (product probability P.Slot) := by
  have c := (measurePreserving_piCongrLeft (fun _ => probability) P.stars).symm
    (MeasurableEquiv.piCongrLeft (fun _ => GroupQ) P.stars)
  exact (measurePreserving_pi _ _ (fun a : P.Slot => flip_law probability (!a.2.2))).comp c

def output (X : P.Slot → GroupQ) := P.orient (P.block (P.separate.symm (H,X,R)))

theorem output_assemble :
    P.output R H (P.perturbed X Y) = P.orient (P.block (P.assemble X Y R H)) := rfl

theorem output_reconstruct (h : P.Nearby B X R L) :
    P.output R H (P.perturbed X (P.solves B X R L)) = P.orient B := by
  rw [output_assemble]
  exact congrArg P.orient (P.block_reconstruct B X R H L h)

end KSVacuum.Haar.Forest.Rect.Mesh
