import KSVacuum.WeakTerminalSplit

/-!
# The exact Haar law of terminal reconstruction
-/

noncomputable section
open Finset MeasureTheory Real
open scoped Quaternion Classical
namespace KSVacuum.Weak.TerminalChart

open Haar Physical Coordinates
variable {L n : ℕ} (hl : 0 < L) (hn : 0 < n)

def restore (hl : 0 < L) (z : Data L n × GroupQ × Values hl n) : Terminal L n :=
  act hl (assemble hl z.2.1 z.2.2) (gauges hl z.1)

theorem assemble_tree (Ω : GroupQ) (v : Values hl n) (i : Branches L n) :
    assemble hl Ω v (branchBond hl i) = 1 := by
  rcases i with ⟨j,e⟩|j
  · simp [branchBond,assemble,e.property]
  simp [branchBond,assemble,seam,show j.val+1 ≠ n by omega]

theorem reassembled (U : Terminal L n) :
    assemble hl (extract hl hn U).2.1 (extract hl hn U).2.2 =
      act hl U (gauges hl (trees hl U))⁻¹ := by
  funext e
  obtain ⟨i,rfl⟩ := (coordinates hl hn).surjective e
  rcases i with i|i
  · change assemble hl _ _ (branchBond hl i) = act hl _ _ (branchBond hl i)
    rw [assemble_tree,tree_link]
  exact close_link hl hn (fixed hl hn U) i

theorem restore_extract (U : Terminal L n) : restore hl (extract hl hn U) = U := by
  rw [restore,reassembled]
  change act hl (act hl U (gauges hl (trees hl U))⁻¹) (gauges hl (trees hl U)) = U
  simpa only [inv_inv] using undo hl U (gauges hl (trees hl U))⁻¹

theorem restore_meas : Measurable (restore hl (n := n)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  exact (((gauges_meas hl (src i)).comp measurable_fst).inv.mul
    ((measurable_pi_apply i).comp ((assemble_cont hl).measurable.comp measurable_snd))).mul
      ((gauges_meas hl (dst hl i)).comp measurable_fst)

include hn in
theorem restore_law : MeasurePreserving (restore hl)
    ((DataLaw L n).prod (probability.prod (ValuesLaw hl n))) (product probability (Bond L n)) := by
  refine ⟨restore_meas hl,?_⟩
  rw [← (extract_law hl hn).map_eq,Measure.map_map (restore_meas hl)
    (extract_law hl hn).measurable,show restore hl ∘ extract hl hn = id from
      funext (restore_extract hl hn),Measure.map_id]

end KSVacuum.Weak.TerminalChart
