import KSVacuum.MicroHeatDyadicBound
import KSVacuum.ChainIntegral

/-!
# Powers of the magnetic transition with interior restrictions
-/

noncomputable section
open Filter Topology Real Finset MeasureTheory
open scoped Quaternion InnerProductSpace ComplexConjugate Classical
namespace KSVacuum.Physical.PW.Micro
open Haar

open TimeRing
open Function (uncurry)

variable {I : Type} [Fintype I]

def stepped (D : Set (LinkField I)) (F : FieldKernel I) : ℕ → FieldKernel I
  | 0 => F
  | n+1 => fun P Q => ∫ Z in D, F P Z * stepped D F n Z Q ∂lawField I

def fieldMask (D : Set (LinkField I)) := D.indicator fun _ : LinkField I => (1 : ℝ)

omit [Fintype I] in
theorem fieldMask_range (D : Set (LinkField I)) (P : LinkField I) :
    fieldMask D P ∈ Set.Icc (0:ℝ) 1 := by
  by_cases e : P ∈ D <;> simp [fieldMask,e]

theorem through_steps (K : Transition (lawField I)) {D : Set (LinkField I)}
    (h : MeasurableSet D) (n : ℕ) (P Q : LinkField I) :
    K.through (fieldMask D) n P Q = stepped D K.k n P Q := by
  induction n generalizing P with
  | zero => exact K.through_zero (f := fieldMask D) P Q
  | succ n ih =>
    rw [K.through_succ (f := fieldMask D) (measurable_const.indicator h) (fieldMask_range D),
      stepped]
    dsimp only
    rw [← integral_indicator h]
    apply integral_congr_ae
    filter_upwards with Z
    rw [ih]
    by_cases e : Z ∈ D <;> simp [e,fieldMask]

theorem stepped_univ (F : FieldKernel I) (n : ℕ) :
    stepped Set.univ F (n+1) = fieldChain F (stepped Set.univ F n) := by
  funext P Q
  rw [stepped,Measure.restrict_univ]
  rfl

variable {F : FieldKernel I} (h : Continuous (uncurry F))
include h

theorem stepped_continuous (n : ℕ) : Continuous (uncurry (stepped Set.univ F n)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [stepped_univ]
    exact field_continuous h ih

theorem stepped_join (m n : ℕ) :
    stepped Set.univ F (m+n+1) = fieldChain (stepped Set.univ F m) (stepped Set.univ F n) := by
  induction m with
  | zero => rw [zero_add,stepped_univ]; rfl
  | succ m ih =>
    rw [Nat.succ_add,stepped_univ,ih,stepped_univ F m,
      field_assoc h (stepped_continuous h m) (stepped_continuous h n)]

end KSVacuum.Physical.PW.Micro
