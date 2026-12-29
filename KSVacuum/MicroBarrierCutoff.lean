import KSVacuum.MicroBarrierRadius
import KSVacuum.MicroBarrierInitial
import KSVacuum.MicroBarrierClock
import KSVacuum.MicroBarrierGerm

/-!
# Smooth extension from a chart by a product cutoff in ambient quaternion coordinates
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

namespace Barrier
open scoped ContDiff
variable {I : Type}

def gate (A : LinkField I) (R T : ℝ) (e : I) (Y : LinkField I) :=
  smoothTransition ((radial T - height A e Y)/(radial T - radial R))

variable [Fintype I] {A Y : LinkField I} {R T S l c : ℝ} {L : Profile I}

def cutoff (A : LinkField I) (R T : ℝ) (Y : LinkField I) := ∏ e, gate A R T e Y

theorem gate_smooth (A : LinkField I) (R T : ℝ) (e : I) (s : ℝ) (Y : LinkField I) :
    SmoothAt (fun _ => gate A R T e) s Y := by
  let f := fun z : Point I => smoothTransition ((radial T - chord A e z)/(radial T - radial R))
  have b : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (chord_smooth A e)).div_const (radial T - radial R))
  have d : ambient f = fun _ => gate A R T e := by
    funext t X
    rw [ambient,gate]
    simp only [f,chord_height]
  rw [← d]
  exact SmoothAt.ambient_of_smooth b.contDiffAt

theorem cutoff_smooth (A : LinkField I) (R T s : ℝ) (Y : LinkField I) :
    SmoothAt (fun _ => cutoff A R T) s Y := by
  suffices b : ∀ F : Finset I, SmoothAt (fun _ X => ∏ e ∈ F, gate A R T e X) s Y from b univ
  intro F
  induction F using Finset.induction_on with
  | empty => simpa only [prod_empty] using SmoothAt.const (s := s) (Y := Y) 1
  | @insert e F he ih =>
    simp only [prod_insert he]
    exact (gate_smooth A R T e s Y).mul ih

variable (hr : 0 < R) (w : R < T) (u : T ≤ π)
include hr w u

theorem cutoff_inside (h : Y ∈ balls A R) : cutoff A R T Y = 1 := by
  apply prod_eq_one
  intro e _
  have p := radial_strict hr.le (by linarith [pi_pos] : T ≤ 2*π) w
  have b := (radial_strict (geodesic_bounds _ _).1
    (by linarith [pi_pos] : R ≤ 2*π) (balls_iff.mp h e)).le
  apply smoothTransition.one_of_one_le
  rw [height_eq,le_div_iff₀ (sub_pos.mpr p),one_mul]
  exact sub_le_sub_left b _

theorem cutoff_outside (h : Y ∉ balls A T) : cutoff A R T Y = 0 := by
  rw [balls_iff] at h
  push Not at h
  obtain ⟨e,he⟩ := h
  apply prod_eq_zero (mem_univ e)
  have p := radial_strict hr.le (by linarith [pi_pos] : T ≤ 2*π) w
  apply smoothTransition.zero_of_nonpos
  rw [height_eq]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (radial_mono (hr.trans w).le (geodesic_bounds _ _).2 he))
    (sub_nonneg.mpr p.le)

end Barrier

end KSVacuum.Physical.PW.Micro
