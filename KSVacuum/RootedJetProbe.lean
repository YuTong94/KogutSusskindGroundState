import KSVacuum.RootedJetPhysical
import KSVacuum.VarianceSymmetryLabels
import KSVacuum.RootedJetCurlRow

/-!
# Signed finite tests in the actual parent chart
-/

noncomputable section
open Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Quaternion Classical RealInnerProductSpace ENNReal
namespace KSVacuum.Haar.Forest.Rect.Mesh

open Atlas TreeChart TreeChart.Series Hessian.Coordinates Linearized Real Finset
open Uneven.Slab.Elliptic.Exhaustion hiding origin project
open Energy.Flow
variable {n m l L : ℕ} [NeZero n] [NeZero m] [NeZero l] (v : Energy.Lattice)
  (fit : FitsWindow n m l L) (s : Finset Series.Slot) {μ : ℝ} (p : 0 ≤ μ)
  (f : Series.Slot → ℝ) (b : ∀ q ∈ s, |f q| ≤ exp (μ*slotDistance v q))

def slotProbe (n m l L : ℕ) (v : Energy.Lattice) (s : Finset Series.Slot) (f : Series.Slot → ℝ) :=
  ∑ q ∈ s, f q • boxDirection n m l L v q

omit [NeZero n] [NeZero m] [NeZero l] in
theorem direction_support (q : Series.Slot) (e : Edge n m l) (j : Fin 3) :
    boxDirection n m l L v q e j ≠ 0 →
      treePick n m l L v q.1 = some e ∧ q.2 = j := by
  intro u
  by_cases a : treePick n m l L v q.1 = some e
  · refine ⟨a,?_⟩
    by_contra h
    simp [boxDirection,insertColour,a,axis_at,Ne.symm h] at u
  simp [boxDirection,insertColour,a] at u

include fit

omit [NeZero n] [NeZero m] [NeZero l] in
theorem probe_value (e : Edge n m l) (j : Fin 3) (q : Series.Slot) (hq : q ∈ s)
    (u : boxDirection n m l L v q e j ≠ 0) :
    slotProbe n m l L v s f e j = f q := by
  obtain ⟨a,d⟩ := direction_support v q e j u
  simp only [slotProbe,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_eq_single_of_mem q hq]
  · simp [boxDirection,insertColour,a,axis_at,d]
  intro q' _ ne
  suffices boxDirection n m l L v q' e j = 0 by rw [this,mul_zero]
  by_contra u'
  obtain ⟨a',d'⟩ := direction_support v q' e j u'
  exact ne (Prod.ext (treePick_unique v L
    (by unfold FitsWindow at fit; omega) (by unfold FitsWindow at fit; omega)
    (by unfold FitsWindow at fit; omega) a' a) (d'.trans d.symm))

theorem direction_near (e : Edge n m l) (q : Series.Slot) (a : treePick n m l L v q.1 = some e)
    (d : ℕ) (g : Near d (project n m l v) e.1) : slotDistance v q ≤ d+1 := by
  unfold treePick at a
  split at a
  · rename_i u
    have j : linkAt n m l q.1 = e := Option.some.inj a
    subst e
    exact (lift_distance v fit q.1 q.2 u.1).trans (Nat.succ_le_succ ((torus_iff ..).mpr g))
  contradiction

include p b in
theorem probe_growing :
    Growing (project n m l v) (8*μ) (1 * exp μ) (slotProbe n m l L v s f) := by
  intro e d g
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [Real.norm_eq_abs]
  by_cases h : ∃ q ∈ s, boxDirection n m l L v q e j ≠ 0
  · obtain ⟨q,hq,u⟩ := h
    rw [probe_value v fit s f e j q hq u,one_mul,← exp_add]
    apply (b q hq).trans
    apply exp_le_exp.mpr
    have le : (slotDistance v q:ℝ) ≤ d+1 :=
      by exact_mod_cast direction_near v fit e q (direction_support v q e j u).1 d g
    linarith only [mul_le_mul_of_nonneg_left le p]
  push Not at h
  have u : slotProbe n m l L v s f e j = 0 := by
    simp only [slotProbe,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact sum_eq_zero fun q hq => mul_eq_zero_of_right _ (h q hq)
  rw [u,abs_zero]
  positivity

end KSVacuum.Haar.Forest.Rect.Mesh
