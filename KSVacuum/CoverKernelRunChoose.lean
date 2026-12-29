import KSVacuum.CoverKernelRunPrefix
import KSVacuum.NominalGrid

/-!
# Identification of the retained index in the manuscript plan
-/

noncomputable section
open Finset Real
open scoped Classical
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas Linearized TreeChart TreeChart.Series
open Uneven Uneven.Slab Uneven.Slab.Elliptic
open Exhaustion.Energy.Flow PeriodicGrid.Forms

namespace RunPlan
variable {N q l m n j i : ℕ} {hm : 1 < m} {x z b : ℝ}

def firstPitch (m N : ℕ) := N / (32*m^Plan.levels m N)

/-- The input counts of the regular tail are exactly the successive
upper counts, and the accumulated pitch at each such input is a power. -/
theorem regular_label (h : q ∈ (Plan.regular m hm j).inputs) :
    ∃ i < j, q = 32*m^(j-i) ∧ (Plan.regular m hm j).factor q = m^i := by
  induction j with
  | zero => exact (Finset.notMem_empty q h).elim
  | succ j ih =>
    have p : 0 < 32*m^j := by positivity
    have r : 32*m^j < 32*m^(j+1) := by
      rw [pow_succ,← mul_assoc]
      exact lt_mul_of_one_lt_right p hm
    let g : KSVacuum.Grid (32*m^(j+1)) (32*m^j) := ⟨p,r.le⟩
    have w : g.pitch = m := by
      rw [Grid.pitch,pow_succ,← mul_assoc,Nat.mul_div_cancel_left _ p]
    change q ∈ (Plan.step g (Plan.regular m hm j)).inputs at h
    change ∃ i < j+1, q = 32*m^(j+1-i) ∧ (Plan.step g (Plan.regular m hm j)).factor q = m^i
    rw [Plan.inputs,Finset.mem_insert] at h
    rcases h with e|t
    · exact ⟨0,Nat.succ_pos _,e,by rw [Plan.factor,ite_eq_left e,pow_zero]⟩
    obtain ⟨i,hi,ei,f⟩ := ih t
    have hn := (Plan.inputs_le t).trans_lt r
    exact ⟨i+1,Nat.succ_lt_succ hi,by rw [Nat.succ_sub_succ_eq_sub]; exact ei,
      by rw [Plan.factor,ite_eq_right hn.ne,w,f,pow_succ']⟩

/-- A retained terminal count of the existing spatial plan determines
a compatible three-dimensional run without changing its nominal spacing. -/
theorem of_terminal (large : 100 ≤ m) (room : 32*m ≤ N)
    (p : 0 < l) (e : 2 ∣ l) (d : q < N)
    (t : (Plan.manuscript m hm N).2.Terminal z b q) :
    ∃ i < Plan.levels m N, RunPlan N q l m (firstPitch m N) i ∧
      (Plan.manuscript m hm N).2.factor q = firstPitch m N * m^i ∧
      spacing m (firstPitch m N) z (i+1) = b := by
  have h := t.mem
  have v := t.value
  let J := Plan.levels m N
  let g : KSVacuum.Grid N (32*m^J) := ⟨by positivity,
    (Nat.le_mul_of_pos_left _ (show 0 < m by omega)).trans (Plan.first_size m hm room).1⟩
  rw [Plan.manuscript,dite_eq_left room] at h
  change q ∈ (Plan.step g (Plan.regular m hm J)).inputs at h
  rw [Plan.inputs,Finset.mem_insert] at h
  obtain ⟨i,hi,ei,f⟩ := regular_label (h.resolve_left d.ne)
  have w : (Plan.manuscript m hm N).2.factor q = firstPitch m N * m^i := by
    rw [Plan.manuscript,dite_eq_left room]
    change (Plan.step g (Plan.regular m hm J)).factor q = _
    rw [Plan.factor,ite_eq_right d.ne,f]
    rfl
  refine ⟨i,hi,?_,w,?_⟩
  · rw [ei]
    exact manuscript_prefix large room p e hi.le
  rw [← v,Plan.nominal,w,spacing,Nat.cast_mul,Nat.cast_pow]
  ring

end RunPlan

end KSVacuum.Haar.Forest.Rect.Mesh
