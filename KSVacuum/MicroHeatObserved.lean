import KSVacuum.MicroHeatDensity

/-!
# Identifying finite-dimensional survival with the killed transition
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open TimeRing

def stays (D : Set GroupQ) (n : ℕ) : Set (Paths GroupQ n) := Set.univ.pi fun _ => D

def mask (D : Set GroupQ) := D.indicator fun _ : GroupQ => (1:ℝ)

theorem stays_measurable {D : Set GroupQ} (hD : MeasurableSet D) (n : ℕ) :
    MeasurableSet (stays D n) :=
  MeasurableSet.univ_pi fun _ => hD

theorem mask_range (D : Set GroupQ) (z : GroupQ) : mask D z ∈ Set.Icc (0:ℝ) 1 := by
  by_cases e : z ∈ D <;> simp [mask,e]

theorem mask_product (D : Set GroupQ) {n : ℕ} (z : Paths GroupQ n) :
    times (mask D) z = if z ∈ stays D n then 1 else 0 := by
  have e : z ∈ stays D n ↔ ∀ i, z i ∈ D := by simp [stays,Set.mem_pi]
  by_cases h : z ∈ stays D n
  · simp only [ite_eq_left h,times]
    exact prod_eq_one fun i _ => Set.indicator_of_mem (e.mp h i) _
  rw [ite_eq_right h]
  obtain ⟨i,x⟩ := not_forall.mp (mt e.mpr h)
  exact prod_eq_zero (mem_univ i) (Set.indicator_of_notMem x _)

variable {s : ℝ} (hs : 0 < s) (u : s ≤ 1) {D : Set GroupQ} (hD : MeasurableSet D)
include hs u hD

theorem through_mask (n : ℕ) (p q : GroupQ) :
    (heatTransition hs u).through (mask D) n p q = killed D s n p q := by
  induction n generalizing p with
  | zero =>
    rw [Transition.through_zero]
    rfl
  | succ n ih =>
    rw [Transition.through_succ (f := mask D) (heatTransition hs u) (measurable_const.indicator hD)
      (mask_range D)]
    change _ = ∫ z in D, oneLink s p z * killed D s n z q ∂probability
    rw [← integral_indicator hD]
    apply integral_congr_ae
    filter_upwards with z
    by_cases e : z ∈ D
    · rw [Set.indicator_of_mem e,ih,mask,Set.indicator_of_mem e,one_mul]
      rfl
    rw [Set.indicator_of_notMem e,mask,Set.indicator_of_notMem e,zero_mul,mul_zero]

theorem observed (n : ℕ) (p q : GroupQ) :
    (∫ z in stays D n, chainDensity s p q z ∂base probability n) = killed D s n p q := by
  rw [← through_mask hs u hD,Transition.through,← integral_indicator (stays_measurable hD n)]
  apply integral_congr_ae
  filter_upwards with z
  rw [mask_product]
  by_cases e : z ∈ stays D n
  · rw [Set.indicator_of_mem e,ite_eq_left e,mul_one]
    rfl
  rw [Set.indicator_of_notMem e,ite_eq_right e,mul_zero]

end KSVacuum.Physical.PW.Micro
