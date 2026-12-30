import KSVacuum.WeakMaxwellSeamAction
import KSVacuum.WeakQuotientPosition

/-!
# Refinement of a cyclic clock preserves the unique seam
-/

noncomputable section
open Filter Topology Real Finset Metric MeasureTheory
open scoped ContDiff Classical NNReal Quaternion
namespace KSVacuum.QuotientVolume.Torus

open Haar Haar.Forest Haar.Forest.Rect.TreeChart.Twisted
open KSVacuum.QuotientVolume.Interval Weak.TerminalChart
variable {N M S d : ℕ} [NeZero N] [NeZero M] [NeZero S] [NeZero d]

omit [NeZero S] [NeZero d] in
theorem slot_last (j : Fin S) (i : Fin d) :
    (finProdFinEquiv (j,i)).val+1 = S*d ↔ i.val+1 = d ∧ j.val+1 = S := by
  change i.val+d*j.val+1 = S*d ↔ _
  have v := Nat.mul_le_mul_left d (Nat.succ_le_of_lt j.isLt)
  rw [Nat.mul_succ,Nat.mul_comm d S] at v
  constructor
  · intro h
    refine ⟨by omega,?_⟩
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (by
      rw [Nat.mul_succ,Nat.mul_comm d S]
      omega)
  · rintro ⟨g,e⟩
    have r := congrArg (fun a => a*d) e
    simp only [Nat.succ_mul,Nat.mul_comm j.val] at r
    omega

theorem advance_cycle :
    advance (NeZero.pos d) (finRotate S) = finRotate (S*d) := by
  funext t
  obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective t
  apply Fin.ext
  simp only [advance_at,turn_value,slot_last]
  by_cases p : i.val+1 < d
  · rw [dite_eq_left p,ite_eq_right (by omega)]
    change i.val+1+d*j.val = i.val+d*j.val+1
    omega
  rw [dite_eq_right p]
  change 0+d*(finRotate S j).val = ite (i.val+1=d ∧ j.val+1=S) 0 (i.val+d*j.val+1)
  rw [turn_value]
  by_cases w : j.val+1=S
  · simp [w,show i.val+1 = d by omega]
  · rw [ite_eq_right w,ite_eq_right (by omega),Nat.mul_succ]
    omega

omit [NeZero S] [NeZero d] in
theorem rotate_cycle (Ω : GroupQ) :
    Interval.rotate (seamAction (S := S) Ω) d = seamAction Ω := by
  funext t
  obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective t
  simp only [rotate_at,seamAction,Weak.TerminalChart.seam,slot_last]
  split
  · rw [ite_eq_right (by omega),turn_id]
  · simp only [show i.val+1 = d by omega,true_and]

end KSVacuum.QuotientVolume.Torus
