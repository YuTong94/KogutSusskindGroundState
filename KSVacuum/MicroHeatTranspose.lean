import KSVacuum.MicroHeatPower
import KSVacuum.MicroHeatPathChain
import KSVacuum.CoverKernelFineTranspose

/-!
# Regrouping the independent bridge coordinates into magnetic transfer steps
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open TimeRing Forest.Rect.Slices

variable {I : Type} [Fintype I] {D : Set (LinkField I)} {m : ℕ}

def observedFields (D : Set (LinkField I)) (m : ℕ) : Set (Walk I m) :=
  transpose I (Fin m) GroupQ ⁻¹' (Set.univ.pi fun _ => D)

omit [Fintype I] in
theorem observedFields_measurable (hD : MeasurableSet D) (m : ℕ) :
    MeasurableSet (observedFields D m) :=
  (transpose I (Fin m) GroupQ).measurable (MeasurableSet.univ_pi fun _ => hD)

omit [Fintype I] in
theorem transposed_mask (D : Set (LinkField I)) (Z : Walk I m) :
    times (fieldMask D) (transpose I (Fin m) GroupQ Z) =
      if Z ∈ observedFields D m then 1 else 0 := by
  have e : Z ∈ observedFields D m ↔ ∀ j, transpose I (Fin m) GroupQ Z j ∈ D := by
    simp [observedFields,Set.mem_pi]
  by_cases h : Z ∈ observedFields D m
  · rw [ite_eq_left h]
    exact prod_eq_one fun j _ => Set.indicator_of_mem (e.mp h j) _
  rw [ite_eq_right h]
  obtain ⟨i,x⟩ := not_forall.mp (mt e.mpr h)
  exact prod_eq_zero (mem_univ i) (Set.indicator_of_notMem x _)

omit [Fintype I] in
theorem transposed_weight (a s : ℝ) (V : LinkField I → ℝ) (P Q : LinkField I)
    (n : ℕ) (Z : Walk I (n+n+1)) :
    pathFactor a (bridgeStep s n) V P Q (transpose I (Fin (n+n+1)) GroupQ Z) =
      weight a s V P Q Z := by
  have e : bridgeStep s n / a = s / (a * (((n+n+1:ℕ):ℝ)+1)) := by
    rw [bridgeStep,div_div]
    push_cast
    congr 1
    ring
  rw [pathFactor,weight,e]
  rfl

variable {V : LinkField I → ℝ} {a s : ℝ}
  (ha : 0 < a) (hs : 0 < s) (v : Continuous V) (p : ∀ Z, 0 ≤ V Z)
  (u : a*s ≤ 1)
include ha hs v p u

theorem transposed_steps (hD : MeasurableSet D) (n : ℕ) (P Q : LinkField I) :
    (∫ Z in observedFields D (n+n+1),
      walkDensity (bridgeStep (a*s) n) P Q (weight a s V P Q) Z ∂walkLaw I (n+n+1)) =
    stepped D (magneticStep a (bridgeStep s n) V) (n+n+1) P Q := by
  have b := (mul_le_mul_of_nonneg_left (bridgeStep_le hs n) ha.le).trans u
  let K := fieldTransition ha (bridgeStep_pos hs n) v p b
  have h := through_steps K hD (n+n+1) P Q
  refine Eq.trans ?_ h
  rw [Transition.through]
  unfold walkLaw base lawField
  rw [← (transpose_law I (Fin (n+n+1)) probability).integral_comp',
    ← integral_indicator (observedFields_measurable hD _)]
  apply integral_congr_ae
  filter_upwards with Z
  have y : a * bridgeStep s n = bridgeStep (a*s) n := by rw [bridgeStep,bridgeStep,mul_div_assoc]
  unfold K
  rw [transposed_mask,field_chain,transposed_weight,y]
  by_cases g : Z ∈ observedFields D (n+n+1)
  · rw [Set.indicator_of_mem g,ite_eq_left g,mul_one]
    rfl
  rw [Set.indicator_of_notMem g,ite_eq_right g,mul_zero]

end KSVacuum.Physical.PW.Micro
